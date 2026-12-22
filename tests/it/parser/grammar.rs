use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::{Command, Stdio},
};
use talia::{ast::*, check, format, lsp, parser};

pub(super) fn read(relative: &str) -> String {
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)).unwrap()
}

fn set<'a>(values: impl IntoIterator<Item = &'a str>) -> BTreeSet<String> {
    values.into_iter().map(str::to_owned).collect()
}

fn outside_strings(text: &str, mut edit: impl FnMut(char, &mut String)) -> String {
    let mut output = String::new();
    let mut characters = text.chars();
    let mut quoted = false;
    while let Some(character) = characters.next() {
        if quoted && character == '\\' {
            output.push(character);
            output.extend(characters.next());
        } else if character == '"' {
            quoted = !quoted;
            output.push(character);
        } else if quoted {
            output.push(character);
        } else {
            edit(character, &mut output);
        }
    }
    output
}

struct PestRule {
    name: String,
    modifier: Option<char>,
    body: String,
}

fn pest_rules() -> Vec<PestRule> {
    let mut rules: Vec<PestRule> = Vec::new();
    for line in read("grammar/talia.pest").lines() {
        if line.starts_with("//") || line.trim().is_empty() {
            continue;
        }
        let header = line.split_once(" = ").filter(|(name, _)| {
            !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        });
        if let Some((name, rest)) = header {
            let modifier = rest.chars().next().filter(|c| matches!(c, '_' | '@'));
            let rest = rest.trim_start_matches(['_', '@']);
            rules.push(PestRule {
                name: name.into(),
                modifier,
                body: rest.strip_prefix('{').expect("rule body").into(),
            });
        } else {
            let rule = rules.last_mut().expect("continuation follows a rule");
            rule.body.push(' ');
            rule.body.push_str(line.trim());
        }
    }
    for rule in &mut rules {
        let body = rule.body.trim().strip_suffix('}').expect("closing brace");
        let spaced = outside_strings(body, |character, output| {
            output.push(if character == '~' { ' ' } else { character });
        });
        rule.body = outside_strings(&spaced, |character, output| {
            if !character.is_whitespace() {
                output.push(character);
            } else if !output.ends_with(' ') {
                output.push(' ');
            }
        })
        .trim()
        .into();
    }
    rules
}

pub(super) fn pest_rule(name: &str) -> String {
    pest_rules()
        .into_iter()
        .find(|rule| rule.name == name)
        .unwrap_or_else(|| panic!("missing rule {name}"))
        .body
}

fn literals(body: &str) -> Vec<String> {
    let mut output = Vec::new();
    let mut characters = body.chars().peekable();
    let mut skip_depth = 0;
    let mut skip_literal = false;
    while let Some(character) = characters.next() {
        match character {
            '!' if characters.peek() == Some(&'(') => {
                characters.next();
                skip_depth = 1;
            }
            '!' if characters.peek() == Some(&'"') => skip_literal = true,
            '(' if skip_depth > 0 => skip_depth += 1,
            ')' if skip_depth > 0 => skip_depth -= 1,
            '"' => {
                let mut literal = String::new();
                while let Some(next) = characters.next() {
                    if next == '\\' {
                        literal.extend(characters.next());
                    } else if next == '"' {
                        break;
                    } else {
                        literal.push(next);
                    }
                }
                if skip_depth == 0 && !skip_literal {
                    output.push(literal);
                }
                skip_literal = false;
            }
            _ => {}
        }
    }
    output
}

pub(super) fn words(body: &str) -> BTreeSet<String> {
    literals(body)
        .into_iter()
        .filter(|literal| literal.chars().all(|c| c.is_ascii_alphabetic()))
        .collect()
}

pub(super) fn reserved_words() -> BTreeSet<String> {
    words(&pest_rule("keyword"))
}

pub(super) fn keyword_shaped_words() -> BTreeSet<String> {
    pest_rules()
        .into_iter()
        .filter(|rule| {
            rule.name.starts_with("kw_")
                || rule.name.ends_with("_keyword")
                || matches!(
                    rule.name.as_str(),
                    "keyword" | "boolean" | "unsupported_primary"
                )
        })
        .flat_map(|rule| words(&rule.body))
        .collect()
}

pub(super) const OPERATOR_RULES: [&str; 11] = [
    "equivalence_operator",
    "implies_operator",
    "or_operator",
    "and_operator",
    "comparison_operator",
    "coalesce_operator",
    "range_operator",
    "additive_operator",
    "multiplicative_operator",
    "unary_operator",
    "power_operator",
];

const STRUCTURAL_OPERATORS: [&str; 5] = ["=", "|->", "->", "|", "?"];

fn section<'a>(document: &'a str, heading: &str) -> &'a str {
    let start = document
        .find(&format!("\n{heading}\n"))
        .unwrap_or_else(|| panic!("missing heading {heading}"))
        + heading.len()
        + 2;
    let body = &document[start..];
    &body[..body.find("\n#").map_or(body.len(), |end| end + 1)]
}

fn table_rows(text: &str) -> Vec<Vec<String>> {
    text.lines()
        .filter(|line| line.starts_with('|'))
        .skip(2)
        .map(|line| {
            let mut cells = Vec::new();
            let mut cell = String::new();
            let mut characters = line.trim().trim_matches('|').chars().peekable();
            while let Some(character) = characters.next() {
                if character == '\\' && characters.peek() == Some(&'|') {
                    cell.push(characters.next().unwrap());
                } else if character == '|' {
                    cells.push(cell.trim().to_string());
                    cell.clear();
                } else {
                    cell.push(character);
                }
            }
            cells.push(cell.trim().to_string());
            cells
        })
        .collect()
}

fn code_spans(cell: &str) -> Vec<String> {
    cell.split('`')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}

fn first_column_words(text: &str) -> BTreeSet<String> {
    table_rows(text)
        .iter()
        .flat_map(|row| code_spans(&row[0]))
        .collect()
}

fn grammar_reference() -> String {
    read("docs/reference/grammar.md")
}

#[test]
fn grammar_reference_states_every_pest_rule() {
    let document = grammar_reference();
    let mut documented = BTreeMap::new();
    let mut fenced = false;
    for line in document.lines() {
        if line == "```ebnf" {
            fenced = true;
        } else if line == "```" {
            fenced = false;
        } else if fenced {
            let (name, _) = line.split_once(" ::= ").expect("one rule per line");
            assert!(
                documented.insert(name.to_string(), line).is_none(),
                "rule {name} is documented twice"
            );
        }
    }
    let rules = pest_rules();
    let pest: BTreeSet<_> = rules.iter().map(|rule| rule.name.clone()).collect();
    let names: BTreeSet<_> = documented.keys().cloned().collect();
    assert_eq!(
        pest.difference(&names).collect::<Vec<_>>(),
        Vec::<&String>::new(),
        "Pest rules missing from docs/reference/grammar.md"
    );
    assert_eq!(
        names.difference(&pest).collect::<Vec<_>>(),
        Vec::<&String>::new(),
        "docs/reference/grammar.md documents rules that grammar/talia.pest no longer has"
    );
    for rule in rules {
        let note = match rule.modifier {
            Some('_') => " (* silent *)",
            Some('@') => " (* atomic *)",
            _ => "",
        };
        let expected = format!("{} ::= {} ;{note}", rule.name, rule.body);
        assert_eq!(
            documented[&rule.name], expected,
            "rule {} changed; update docs/reference/grammar.md",
            rule.name
        );
    }
}

fn expression(source: &str) -> Expr {
    let declarations = parser::parse("precedence.tal", &format!("const value = {source}\n"))
        .unwrap_or_else(|error| panic!("{source}: {error}"));
    let DeclKind::Const(value, _) = &declarations[0].kind else {
        unreachable!()
    };
    value.clone()
}

#[test]
fn hash_comments_end_at_the_line_and_strings_keep_hashes_and_slashes() {
    let source = "# whole line\nconst text = \"# and // stay in the string\" # trailing\nconst value = 7 // 2 # rounds down\n";
    let declarations = parser::parse("comments.tal", source).unwrap();
    assert_eq!(declarations.len(), 2);
}

fn grouping(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Name(name) => name.clone(),
        ExprKind::Int(value) => value.clone(),
        ExprKind::Binary(operator, left, right) => {
            let operator = operator
                .strip_prefix("$mixed_coalesce$")
                .unwrap_or(operator);
            format!("({} {operator} {})", grouping(left), grouping(right))
        }
        ExprKind::Unary(operator, value) => format!("({operator}{})", grouping(value)),
        ExprKind::Parenthesized(value) => format!("({})", grouping(value)),
        ExprKind::Call(callee, arguments) => format!(
            "{}({})",
            grouping(callee),
            arguments
                .iter()
                .map(grouping)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExprKind::Index(value, key) => format!("{}[{}]", grouping(value), grouping(key)),
        ExprKind::Member(value, name) => format!("{}.{name}", grouping(value)),
        other => panic!("unexpected expression {other:?}"),
    }
}

fn precedence_levels(document: &str, heading: &str) -> BTreeMap<usize, (BTreeSet<String>, String)> {
    let mut levels: BTreeMap<usize, (BTreeSet<String>, String)> = BTreeMap::new();
    for row in table_rows(section(document, heading)) {
        let Ok(level) = row[0].parse() else {
            continue;
        };
        let entry = levels.entry(level).or_default();
        entry.0.extend(code_spans(&row[1]));
        entry.1 = row.get(2).cloned().unwrap_or_default();
    }
    levels
}

#[test]
fn precedence_table_matches_the_parser() {
    let levels = precedence_levels(
        &grammar_reference(),
        "## Operator precedence and associativity",
    );
    assert_eq!(
        levels.keys().copied().collect::<Vec<_>>(),
        (1..=12).collect::<Vec<_>>()
    );
    for (index, rule) in OPERATOR_RULES.iter().enumerate() {
        let tokens: BTreeSet<_> = literals(&pest_rule(rule)).into_iter().collect();
        assert_eq!(
            levels[&(index + 1)].0,
            tokens,
            "level {} ({rule})",
            index + 1
        );
        let expected = if index == 9 {
            "prefix"
        } else if index == 1 || index == 4 {
            "none"
        } else if index == 5 || index == 10 {
            "right"
        } else {
            "left"
        };
        assert_eq!(levels[&(index + 1)].1, expected, "level {}", index + 1);
    }
    assert_eq!(levels[&12].1, "postfix");

    let language = precedence_levels(
        &read("docs/reference/language.md"),
        "## Operators and precedence",
    );
    for level in 1..=11 {
        assert_eq!(
            language[&level].0, levels[&level].0,
            "language.md level {level}"
        );
    }

    let binary = |level: usize| levels[&level].0.iter().cloned().collect::<Vec<_>>();
    let mut checked = 0;
    for weak_level in 1..=9 {
        for weak in binary(weak_level) {
            if weak_level == 2 || weak_level == 5 {
                assert!(
                    parser::parse(
                        "comparison.tal",
                        &format!("const value = a {weak} b {weak} c\n")
                    )
                    .is_err(),
                    "{weak} must not chain"
                );
            } else if weak == "??" {
                assert_eq!(
                    grouping(&expression(&format!("a {weak} b {weak} c"))),
                    format!("(a {weak} (b {weak} c))"),
                    "{weak} associates right"
                );
            } else {
                assert_eq!(
                    grouping(&expression(&format!("a {weak} b {weak} c"))),
                    format!("((a {weak} b) {weak} c)"),
                    "{weak} associates left"
                );
            }
            if weak_level == 9 {
                continue;
            }
            for strong in binary(weak_level + 1) {
                assert_eq!(
                    grouping(&expression(&format!("a {weak} b {strong} c"))),
                    format!("(a {weak} (b {strong} c))")
                );
                assert_eq!(
                    grouping(&expression(&format!("a {strong} b {weak} c"))),
                    format!("((a {strong} b) {weak} c)")
                );
                checked += 2;
            }
        }
    }
    for prefix in binary(10) {
        for product in binary(9) {
            assert_eq!(
                grouping(&expression(&format!("{prefix}a {product} b"))),
                format!("(({prefix}a) {product} b)")
            );
            assert_eq!(
                grouping(&expression(&format!("a {product} {prefix}b"))),
                format!("(a {product} ({prefix}b))")
            );
            checked += 2;
        }
        for postfix in ["f(a)", "m[a]", "r.field"] {
            assert_eq!(
                grouping(&expression(&format!("{prefix}{postfix}"))),
                format!("({prefix}{postfix})")
            );
            checked += 1;
        }
        assert_eq!(
            grouping(&expression(&format!("{prefix} {prefix}a"))),
            format!("({prefix}({prefix}a))")
        );
    }
    assert_eq!(grouping(&expression("-2 ^ 2")), "(-(2 ^ 2))");
    assert_eq!(grouping(&expression("2 ^ 3 ^ 2")), "(2 ^ (3 ^ 2))");
    assert_eq!(grouping(&expression("(-2) ^ 2")), "(((-2)) ^ 2)");
    assert_eq!(grouping(&expression("f(a)[b].c(d)")), "f(a)[b].c(d)");
    assert!(checked > 40, "{checked}");
}

#[test]
fn reserved_and_contextual_words_match_the_grammar() {
    let document = grammar_reference();
    let reserved = reserved_words();
    assert_eq!(
        first_column_words(section(&document, "### Globally reserved words")),
        reserved
    );
    let contextual: BTreeSet<_> = keyword_shaped_words()
        .difference(&reserved)
        .cloned()
        .collect();
    assert!(
        set(["constraint", "view", "check"]).is_subset(&contextual),
        "spec-clause words must stay contextual"
    );
    assert_eq!(
        first_column_words(section(&document, "### Contextual words")),
        contextual
    );

    let accepted: BTreeSet<_> = reserved
        .iter()
        .filter(|word| parser::parse("word.tal", &format!("const value = {word}\n")).is_ok())
        .cloned()
        .collect();
    assert_eq!(accepted, set(["False", "True"]));
    for word in &contextual {
        parser::parse("word.tal", &format!("const {word} = 1\n"))
            .unwrap_or_else(|error| panic!("contextual {word}: {error}"));
    }
    for word in &reserved {
        assert!(
            parser::parse("word.tal", &format!("const {word} = 1\n")).is_err(),
            "reserved {word} was accepted as a binding"
        );
    }
}

fn checker_source_between(start: &str, end: &str) -> String {
    let source = [
        read("src/check/builtins.rs"),
        read("src/check/declaration_registration.rs"),
    ]
    .join("\n");
    let first = source
        .find(start)
        .unwrap_or_else(|| panic!("check.rs: {start}"));
    let length = source[first..]
        .find(end)
        .unwrap_or_else(|| panic!("check.rs: {end}"));
    source[first..first + length].to_string()
}

fn checker_builtin_arities() -> BTreeMap<String, BTreeSet<Option<usize>>> {
    let table = checker_source_between("let arity = match name {", "_ => return Ok(None)");
    let mut arities: BTreeMap<String, BTreeSet<Option<usize>>> = BTreeMap::new();
    let mut pending = Vec::new();
    for (index, part) in table.split('"').enumerate() {
        if index % 2 == 1 {
            pending.push(part.to_string());
        } else if let Some(rest) = part.trim_start().strip_prefix("=>") {
            let rest = rest.trim_start();
            let arity = if let Some(number) = rest.strip_prefix("Some(") {
                Some(number.split(')').next().unwrap().parse().unwrap())
            } else {
                assert!(rest.starts_with("None"), "unexpected arity {rest}");
                None
            };
            for name in pending.drain(..) {
                arities.entry(name).or_default().insert(arity);
            }
        }
    }
    assert!(pending.is_empty());
    for (name, arity) in [
        ("min", 1),
        ("max", 1),
        ("option.unwrap_or", 2),
        ("option.has_value", 1),
        ("option.map", 2),
    ] {
        arities.entry(name.into()).or_default().insert(Some(arity));
    }
    arities
}

#[test]
fn library_signatures_match_the_checker_builtin_table() {
    let document = grammar_reference();
    let mut documented: BTreeMap<String, BTreeSet<Option<usize>>> = BTreeMap::new();
    for row in table_rows(section(&document, "## Standard library signatures")) {
        let signature = &code_spans(&row[0])[0];
        let (name, rest) = signature.split_once('(').unwrap();
        let mut depth = 1;
        let mut parameters = String::new();
        for character in rest.chars() {
            depth += match character {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            if depth == 0 {
                break;
            }
            parameters.push(character);
        }
        let mut count = usize::from(!parameters.trim().is_empty());
        let mut depth = 0;
        for character in parameters.chars() {
            match character {
                '(' => depth += 1,
                ')' => depth -= 1,
                ',' if depth == 0 => count += 1,
                _ => {}
            }
        }
        let arity = (!parameters.contains("...")).then_some(count);
        assert!(
            documented
                .entry(name.to_string())
                .or_default()
                .insert(arity),
            "{name} documents arity {arity:?} twice"
        );
    }
    let checker = checker_builtin_arities();
    assert_eq!(documented, checker);

    for (name, arities) in checker {
        if arities.contains(&None) {
            continue;
        }
        let arity = arities.iter().flatten().max().copied().unwrap();
        let arguments = vec!["1"; arity + 1].join(", ");
        let source = format!(
            "state ready\ninit {{ ready = False }}\nstep {{ next {{}} }}\nconst value = {name}({arguments})\n"
        );
        let error = check::check(parser::parse("arity.tal", &source).unwrap())
            .map(|_| ())
            .expect_err(&name);
        let diagnostic_name = name.strip_prefix("option.").unwrap_or(&name);
        assert!(
            error
                .message
                .contains(&format!("wrong argument count for {diagnostic_name}")),
            "{name}: {error}"
        );
    }

    let redeclared = checker_source_between(
        "if [\n                \"all\",",
        ".contains(&d.name.as_str())",
    )
    .split('"')
    .skip(1)
    .step_by(2)
    .map(str::to_owned)
    .collect::<BTreeSet<_>>();
    assert_eq!(
        first_column_words(section(&document, "### Builtin names")),
        redeclared
    );
}

#[test]
fn audit_examples_have_the_documented_parser_result() {
    let document = grammar_reference();
    let mut cases = 0;
    for heading in [
        "### Line breaks and lookahead",
        "### Keywords used as identifiers",
        "### Other recognized-but-invalid forms",
    ] {
        for row in table_rows(section(&document, heading)) {
            let [id, _, example, result, decision] = row.as_slice() else {
                panic!("{heading}: malformed row {row:?}")
            };
            let source = code_spans(example)[0].replace("\\n", "\n");
            let parsed = parser::parse("audit.tal", &source);
            match result.as_str() {
                "accepts" => assert!(parsed.is_ok(), "{id}: {:?}", parsed.err()),
                "rejects" => assert!(parsed.is_err(), "{id} was accepted"),
                other => panic!("{id}: unknown result {other}"),
            }
            assert!(!decision.is_empty(), "{id}: decision must be documented");
            cases += 1;
        }
    }
    assert!(cases >= 15, "{cases}");
}

const EDITOR_SYNTAX: [&str; 2] = [
    "editor/lazyvim/syntax/talia.vim",
    "editor/lazyvim/after/syntax/talia.vim",
];

const GLEAM_KEYWORDS: [&str; 5] = ["case", "const", "fn", "let", "type"];

fn editor_syntax_keywords() -> (BTreeSet<String>, String) {
    let mut keywords = BTreeSet::new();
    let mut patterns = String::new();
    for path in EDITOR_SYNTAX {
        for line in read(path).lines() {
            let mut parts = line.split_whitespace();
            match (parts.next(), parts.next()) {
                (Some("syntax"), Some("keyword")) => {
                    parts.next();
                    keywords.extend(
                        parts
                            .filter(|part| {
                                !part.contains('=')
                                    && !matches!(*part, "contained" | "skipwhite" | "skipempty")
                            })
                            .map(str::to_owned),
                    );
                }
                (Some("syntax"), Some("match")) => {
                    patterns.push_str(line);
                    patterns.push('\n');
                }
                _ => {}
            }
        }
    }
    (keywords, patterns)
}

fn fixture_tokens() -> BTreeSet<String> {
    let source = read("editor/lazyvim/check-talia.lua");
    let mut tokens = source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("check(\""))
        .filter_map(|rest| rest.split("\", \"").nth(1))
        .map(|token| token.to_string())
        .collect::<BTreeSet<_>>();
    if let Some((_, list)) = source.split_once("for _, token in ipairs({")
        && let Some((list, _)) = list.split_once("}) do")
    {
        tokens.extend(list.split('\'').skip(1).step_by(2).map(str::to_owned));
    }
    tokens
}

#[test]
fn editor_and_formatter_agree_with_the_grammar() {
    let reserved = reserved_words();
    let contextual: BTreeSet<_> = keyword_shaped_words()
        .difference(&reserved)
        .cloned()
        .collect();
    let language_words: BTreeSet<_> = reserved.union(&contextual).cloned().collect();
    let builtins: BTreeSet<String> = BTreeSet::new();

    assert_eq!(set(format::LANGUAGE_KEYWORDS.iter().copied()), reserved);
    assert_eq!(set(lsp::LANGUAGE_KEYWORDS.iter().copied()), reserved);

    let (keywords, patterns) = editor_syntax_keywords();
    for word in &language_words {
        let matched = patterns.contains(&format!("@{word}\\>"))
            || patterns.contains(&format!("\\<{word}\\>"))
            || patterns.contains(&format!("\\<\\%({word}\\|"))
            || patterns.contains(&format!("\\|{word}\\)\\>"));
        assert!(
            keywords.contains(word) || matched || GLEAM_KEYWORDS.contains(&word.as_str()),
            "editor syntax does not highlight {word}"
        );
    }
    for keyword in &keywords {
        assert!(
            language_words.contains(keyword) || builtins.contains(keyword),
            "editor highlights {keyword}, which is not a Talia keyword"
        );
    }

    let tokens = fixture_tokens();
    let fixture_words: BTreeSet<_> = tokens
        .iter()
        .flat_map(|token| {
            token
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect();
    for word in &language_words {
        assert!(
            fixture_words.contains(word),
            "check-talia.lua has no token check for {word}"
        );
    }
    let mut operators: BTreeSet<String> = OPERATOR_RULES
        .iter()
        .flat_map(|rule| literals(&pest_rule(rule)))
        .collect();
    operators.extend(set(STRUCTURAL_OPERATORS));
    for operator in &operators {
        assert!(
            tokens.contains(operator),
            "check-talia.lua has no token check for {operator}"
        );
    }

    let format_source = read("src/format/alignment.rs");
    let rust_block_words: BTreeSet<_> = format_source
        [format_source.find("fn is_block_word").unwrap()..]
        .split_once("\n}\n")
        .unwrap()
        .0
        .split('"')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect();
    for word in &rust_block_words {
        assert!(
            language_words.contains(word),
            "formatter block word {word} is not a Talia keyword"
        );
    }

    let formatter_operators = set(format::LANGUAGE_OPERATORS.iter().copied());
    let mut symbolic: BTreeSet<_> = OPERATOR_RULES
        .iter()
        .flat_map(|rule| literals(&pest_rule(rule)))
        .collect();
    symbolic.extend(set(STRUCTURAL_OPERATORS));
    assert_eq!(formatter_operators, symbolic);
    assert_eq!(set(lsp::LANGUAGE_OPERATORS.iter().copied()), symbolic);
}

#[test]
fn editor_highlighting_fixtures_pass_in_neovim() {
    let nvim = Command::new("nvim")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok();
    if crate::support::skip_optional("nvim", nvim, "editor_highlighting_fixtures_pass_in_neovim") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let output_directory =
        std::env::temp_dir().join(format!("talia-highlight-{}", std::process::id()));
    fs::create_dir_all(&output_directory).unwrap();
    let output = Command::new("nvim")
        .args(["--headless", "-l"])
        .arg(root.join("editor/lazyvim/check-talia.lua"))
        .arg(root.join("editor/lazyvim"))
        .arg(root)
        .arg(&output_directory)
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&output_directory);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(text.contains("token checks passed"), "{text}");
}
