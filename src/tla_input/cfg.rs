use super::lexer::{Tok, Token, lex};
use super::{Place, Refusal};

pub fn typed_model_value(name: &str) -> bool {
    name.len() > 2 && name.as_bytes()[1] == b'_'
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Int(i64),
    Str(String),
    Bool(bool),
    Model(String),
    Set(Vec<Value>),
    Tuple(Vec<Value>),
}

#[derive(Clone, Debug)]
pub enum Constant {
    Value(String, Value, Place),
    Replace(String, String, Place),
}

#[derive(Clone, Debug, Default)]
pub struct Cfg {
    pub file: String,
    pub constants: Vec<Constant>,
    pub specification: Option<(String, Place)>,
    pub init: Option<(String, Place)>,
    pub next: Option<(String, Place)>,
    pub invariants: Vec<(String, Place)>,
    pub properties: Vec<(String, Place)>,
    pub constraints: Vec<(String, Place)>,
    pub action_constraints: Vec<(String, Place)>,
    pub symmetry: Option<(String, Place)>,
    pub view: Option<(String, Place)>,
    pub check_deadlock: bool,
    pub alias: Option<(String, Place)>,
    pub postconditions: Vec<(String, Place)>,
    pub scoped: Vec<(String, String, String, Place)>,
    pub scoped_values: Vec<(String, String, Value, Place)>,
}

const SECTIONS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "CHECK_DEADLOCK",
    "ALIAS",
    "POSTCONDITION",
];

pub fn parse(file: &str, text: &str) -> Result<Cfg, Refusal> {
    let tokens: Vec<Token> = lex(file, text)?
        .into_iter()
        .filter(|token| token.comment().is_none())
        .collect();
    let mut cfg = Cfg {
        file: file.into(),
        check_deadlock: true,
        ..Cfg::default()
    };
    let mut at = 0;
    let section =
        |token: &Token| matches!(&token.tok, Tok::Word(word) if SECTIONS.contains(&word.as_str()));
    while at < tokens.len() {
        let token = &tokens[at];
        let place = token.place(file);
        let Tok::Word(word) = &token.tok else {
            return Err(Refusal::syntax(place, "expected a cfg keyword"));
        };
        let word = word.clone();
        at += 1;
        let mut names = Vec::new();
        if word == "CONSTANT" || word == "CONSTANTS" {
            while at < tokens.len() && !section(&tokens[at]) {
                let place = tokens[at].place(file);
                let Tok::Word(name) = &tokens[at].tok else {
                    return Err(Refusal::syntax(place, "expected a constant name"));
                };
                let name = name.clone();
                at += 1;
                match tokens.get(at) {
                    Some(token) if token.is_op("<-") => {
                        at += 1;
                        let mut module = None;
                        if tokens.get(at).is_some_and(|token| token.is_op("[")) {
                            let Some(Tok::Word(scope)) =
                                tokens.get(at + 1).map(|token| token.tok.clone())
                            else {
                                return Err(Refusal::syntax(place, "expected a module in <-[M]"));
                            };
                            module = Some(scope);
                            at += 3;
                        }
                        let Some(Tok::Word(definition)) =
                            tokens.get(at).map(|token| token.tok.clone())
                        else {
                            return Err(Refusal::syntax(place, "expected a definition after <-"));
                        };
                        at += 1;
                        match module {
                            Some(module) => cfg.scoped.push((name, module, definition, place)),
                            None => cfg
                                .constants
                                .push(Constant::Replace(name, definition, place)),
                        }
                    }
                    Some(token) if token.is_op("=") => {
                        at += 1;
                        let mut module = None;
                        if tokens.get(at).is_some_and(|token| token.is_op("[")) {
                            let Some(Tok::Word(scope)) =
                                tokens.get(at + 1).map(|token| token.tok.clone())
                            else {
                                return Err(Refusal::syntax(place, "expected a module in = [M]"));
                            };
                            module = Some(scope);
                            at += 3;
                        }
                        let value = value(file, &tokens, &mut at)?;
                        match module {
                            Some(module) => cfg.scoped_values.push((name, module, value, place)),
                            None => cfg.constants.push(Constant::Value(name, value, place)),
                        }
                    }
                    _ => {
                        return Err(Refusal::syntax(
                            place,
                            "expected = or <- after the constant",
                        ));
                    }
                }
            }
            continue;
        }
        while at < tokens.len() && !section(&tokens[at]) {
            let place = tokens[at].place(file);
            match &tokens[at].tok {
                Tok::Word(name) => names.push((name.clone(), place)),
                _ => return Err(Refusal::syntax(place, "expected a name")),
            }
            at += 1;
        }
        let one = |names: &mut Vec<(String, Place)>| -> Result<(String, Place), Refusal> {
            if names.len() == 1 {
                Ok(names.remove(0))
            } else {
                Err(Refusal::syntax(
                    place.clone(),
                    &format!("{word} takes one name"),
                ))
            }
        };
        match word.as_str() {
            "INIT" => cfg.init = Some(one(&mut names)?),
            "NEXT" => cfg.next = Some(one(&mut names)?),
            "SPECIFICATION" => cfg.specification = Some(one(&mut names)?),
            "INVARIANT" | "INVARIANTS" => cfg.invariants.extend(names),
            "PROPERTY" | "PROPERTIES" => cfg.properties.extend(names),
            "CONSTRAINT" | "CONSTRAINTS" => cfg.constraints.extend(names),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => cfg.action_constraints.extend(names),
            "SYMMETRY" => cfg.symmetry = Some(one(&mut names)?),
            "VIEW" => cfg.view = Some(one(&mut names)?),
            "ALIAS" => cfg.alias = Some(one(&mut names)?),
            "CHECK_DEADLOCK" => {
                let (flag, flag_place) = one(&mut names)?;
                cfg.check_deadlock = match flag.as_str() {
                    "TRUE" => true,
                    "FALSE" => false,
                    _ => {
                        return Err(Refusal::syntax(
                            flag_place,
                            "CHECK_DEADLOCK takes TRUE or FALSE",
                        ));
                    }
                };
            }
            "POSTCONDITION" => cfg.postconditions.extend(names),
            _ => {
                return Err(Refusal::syntax(
                    place,
                    &format!("unknown cfg keyword {word}"),
                ));
            }
        }
    }
    Ok(cfg)
}

fn value(file: &str, tokens: &[Token], at: &mut usize) -> Result<Value, Refusal> {
    let Some(token) = tokens.get(*at) else {
        return Err(Refusal::syntax(Place::new(file, 1, 1), "expected a value"));
    };
    let place = token.place(file);
    *at += 1;
    Ok(match &token.tok {
        Tok::Number(number) => Value::Int(*number),
        Tok::Op(op) if op == "-" => match tokens.get(*at).map(|token| token.tok.clone()) {
            Some(Tok::Number(number)) => {
                *at += 1;
                Value::Int(-number)
            }
            _ => return Err(Refusal::syntax(place, "expected a number after -")),
        },
        Tok::Str(text) => Value::Str(text.clone()),
        Tok::Word(word) if word == "TRUE" => Value::Bool(true),
        Tok::Word(word) if word == "FALSE" => Value::Bool(false),
        Tok::Word(word) => Value::Model(word.clone()),
        Tok::Op(op) if op == "<<" => {
            return Err(Refusal::unsupported(
                place,
                "a tuple <<...>> as a cfg value (census CON4: TLC 1.7.4 and the pinned 1.8 build do not read a tuple in a cfg file)",
            ));
        }
        Tok::Op(op) if op == "{" || op == "<<" => {
            let close = if op == "{" { "}" } else { ">>" };
            let mut items = Vec::new();
            if tokens.get(*at).is_some_and(|token| token.is_op(close)) {
                *at += 1;
            } else {
                loop {
                    items.push(value(file, tokens, at)?);
                    match tokens.get(*at) {
                        Some(token) if token.is_op(",") => *at += 1,
                        Some(token) if token.is_op(close) => {
                            *at += 1;
                            break;
                        }
                        _ => return Err(Refusal::syntax(place, &format!("expected , or {close}"))),
                    }
                }
            }
            if op == "{" {
                Value::Set(items)
            } else {
                Value::Tuple(items)
            }
        }
        _ => return Err(Refusal::syntax(place, "expected a value")),
    })
}

pub fn write(cfg: &Cfg, invariants: &[&str], properties: &[&str], deadlock: bool) -> String {
    let mut text = String::new();
    let key = |at: &Place| (at.line, at.col);
    let mut scoped: Vec<(&Place, String)> = Vec::new();
    for (name, module, target, at) in &cfg.scoped {
        scoped.push((at, format!("{name} <-[{module}] {target}")));
    }
    for (name, module, value, at) in &cfg.scoped_values {
        scoped.push((at, format!("{name} = [{module}]{}", value_text(value))));
    }
    scoped.sort_by_key(|(at, _)| key(at));
    let mut scoped = scoped.into_iter().peekable();
    let mut lines = Vec::new();
    for constant in &cfg.constants {
        let (at, line) = match constant {
            Constant::Value(name, value, at) => (at, format!("{name} = {}", value_text(value))),
            Constant::Replace(name, target, at) => (at, format!("{name} <- {target}")),
        };
        while let Some((_, before)) = scoped.next_if(|(scoped_at, _)| key(scoped_at) < key(at)) {
            lines.push(before);
        }
        lines.push(line);
    }
    lines.extend(scoped.map(|(_, line)| line));
    if !lines.is_empty() {
        text.push_str("CONSTANTS\n");
        for line in lines {
            text.push_str(&format!("  {line}\n"));
        }
    }
    if let Some((name, _)) = &cfg.specification {
        text.push_str(&format!("SPECIFICATION {name}\n"));
    }
    if let Some((name, _)) = &cfg.init {
        text.push_str(&format!("INIT {name}\n"));
    }
    if let Some((name, _)) = &cfg.next {
        text.push_str(&format!("NEXT {name}\n"));
    }
    let lists: [(&str, Vec<&str>); 4] = [
        (
            "CONSTRAINT",
            cfg.constraints
                .iter()
                .map(|(name, _)| name.as_str())
                .collect(),
        ),
        (
            "ACTION_CONSTRAINT",
            cfg.action_constraints
                .iter()
                .map(|(name, _)| name.as_str())
                .collect(),
        ),
        ("INVARIANT", invariants.to_vec()),
        ("PROPERTY", properties.to_vec()),
    ];
    for (keyword, names) in lists {
        for name in names {
            text.push_str(&format!("{keyword} {name}\n"));
        }
    }
    if let Some((name, _)) = &cfg.symmetry {
        text.push_str(&format!("SYMMETRY {name}\n"));
    }
    if let Some((name, _)) = &cfg.view {
        text.push_str(&format!("VIEW {name}\n"));
    }
    text.push_str(if deadlock {
        "CHECK_DEADLOCK TRUE\n"
    } else {
        "CHECK_DEADLOCK FALSE\n"
    });
    text
}

fn value_text(value: &Value) -> String {
    match value {
        Value::Int(number) => number.to_string(),
        Value::Str(text) => format!("{text:?}"),
        Value::Bool(flag) => (if *flag { "TRUE" } else { "FALSE" }).into(),
        Value::Model(name) => name.clone(),
        Value::Set(items) => format!(
            "{{{}}}",
            items.iter().map(value_text).collect::<Vec<_>>().join(", ")
        ),
        Value::Tuple(items) => format!(
            "<<{}>>",
            items.iter().map(value_text).collect::<Vec<_>>().join(", ")
        ),
    }
}
