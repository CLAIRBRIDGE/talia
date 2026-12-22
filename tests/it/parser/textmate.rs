use super::grammar::{
    OPERATOR_RULES, keyword_shaped_words, pest_rule, read, reserved_words, words,
};
use serde_json::Value;
use std::collections::BTreeSet;

const TEXTMATE_GRAMMAR: &str = "editor/textmate/talia.tmLanguage.json";

const PATTERN_EXCEPTIONS: [(&str, &str); 2] = [
    (
        "minus",
        "legacy word: the `pick` lookahead keeps it so that `pick minus` stays a name",
    ),
    (
        "div",
        "legacy word: the `pick` lookahead keeps it so that `pick div` stays a name",
    ),
];

fn patterns(value: &Value, output: &mut Vec<String>) {
    match value {
        Value::Object(object) => {
            for (key, child) in object {
                match (key.as_str(), child) {
                    ("match" | "begin" | "end", Value::String(text)) => output.push(text.clone()),
                    _ => patterns(child, output),
                }
            }
        }
        Value::Array(items) => items.iter().for_each(|item| patterns(item, output)),
        _ => {}
    }
}

fn pattern_words(patterns: &[String]) -> BTreeSet<String> {
    let mut words = BTreeSet::new();
    for pattern in patterns {
        let mut text = String::new();
        let mut characters = pattern.chars();
        while let Some(character) = characters.next() {
            if character == '\\' {
                characters.next();
                text.push(' ');
            } else {
                text.push(character);
            }
        }
        words.extend(
            text.split(|c: char| !c.is_ascii_alphabetic())
                .filter(|word| word.len() >= 2)
                .map(str::to_owned),
        );
    }
    words
}

#[test]
fn textmate_grammar_is_valid_and_agrees_with_the_parser_grammar() {
    let grammar: Value = serde_json::from_str(&read(TEXTMATE_GRAMMAR))
        .unwrap_or_else(|error| panic!("{TEXTMATE_GRAMMAR} is not valid JSON: {error}"));
    assert_eq!(grammar["scopeName"], "source.talia");
    assert_eq!(grammar["fileTypes"], serde_json::json!(["tal"]));
    assert!(grammar["name"].is_string());
    let top = grammar["patterns"].as_array().expect("top-level patterns");
    let repository = grammar["repository"].as_object().expect("repository");
    for entry in top {
        let name = entry["include"].as_str().expect("an include");
        assert!(
            repository.contains_key(name.trim_start_matches('#')),
            "{name} is not in the repository"
        );
    }
    let mut regexes = Vec::new();
    patterns(&grammar, &mut regexes);
    assert!(
        !regexes.is_empty() && !top.is_empty(),
        "the grammar has no patterns"
    );
    assert!(
        !grammar.to_string().contains("\"include\":\"source."),
        "the file must not include another grammar"
    );

    let reserved = reserved_words();
    let contextual: BTreeSet<_> = keyword_shaped_words()
        .difference(&reserved)
        .cloned()
        .collect();
    let operator_words: BTreeSet<_> = OPERATOR_RULES
        .iter()
        .flat_map(|rule| words(&pest_rule(rule)))
        .collect();
    let language_words: BTreeSet<_> = reserved
        .iter()
        .chain(&contextual)
        .chain(&operator_words)
        .cloned()
        .collect();
    let highlighted = pattern_words(&regexes);

    for word in &language_words {
        assert!(
            highlighted.contains(word),
            "{TEXTMATE_GRAMMAR} has no pattern for the word {word}"
        );
    }
    for word in highlighted
        .iter()
        .filter(|word| word.chars().all(|c| c.is_ascii_lowercase()))
    {
        let excepted = PATTERN_EXCEPTIONS.iter().any(|(name, _)| name == word);
        assert!(
            language_words.contains(word) || excepted,
            "{TEXTMATE_GRAMMAR} has a pattern for {word}, which is not a Talia keyword"
        );
    }
}
