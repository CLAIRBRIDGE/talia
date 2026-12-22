use super::super::ast::{Def, DefBody, Module, Unit};
use super::super::lexer::{Tok, Token};
use super::super::{Place, Refusal};
use super::check::{closest, fits};
use super::{Annotation, Declared, Target, error, parse_comment, parse_entry};
use std::path::Path;

type R<T> = Result<T, Refusal>;

struct Decls<'a> {
    items: Vec<(Place, Target)>,
    defs: Vec<&'a Def>,
}

impl<'a> Decls<'a> {
    fn of(module: &'a Module) -> Self {
        let mut items = Vec::new();
        let mut defs = Vec::new();
        for unit in &module.units {
            match unit {
                Unit::Constants(names) => items.extend(
                    names
                        .iter()
                        .map(|(name, _, at)| (at.clone(), Target::Constant(name.clone()))),
                ),
                Unit::Variables(names) => items.extend(
                    names
                        .iter()
                        .map(|(name, at)| (at.clone(), Target::Variable(name.clone()))),
                ),
                Unit::Def(def) if !matches!(def.body, DefBody::Instance(_)) => {
                    items.push((def.at.clone(), Target::Operator(def.name.clone())));
                    defs.push(def);
                }
                _ => {}
            }
        }
        Self { items, defs }
    }
    fn at(&self, line: usize, col: usize) -> Option<&Target> {
        self.items
            .iter()
            .find(|(at, _)| at.line == line && at.col == col)
            .map(|(_, target)| target)
    }
    fn named(&self, name: &str) -> Option<&Target> {
        self.items
            .iter()
            .map(|(_, target)| target)
            .find(|target| matches!(target, Target::Variable(n) | Target::Constant(n) | Target::Operator(n) if n == name))
    }
    fn def(&self, target: &Target) -> Option<&'a Def> {
        match target {
            Target::Operator(name) => self.defs.iter().copied().find(|def| def.name == *name),
            _ => None,
        }
    }
}

fn targets_declaration(annotation: &Annotation) -> bool {
    !matches!(
        annotation,
        Annotation::TypeDecl(_) | Annotation::None(Some(_))
    )
}

fn end_line(token: &Token) -> usize {
    match &token.tok {
        Tok::Comment(body) | Tok::BlockComment(body) => token.line + body.matches('\n').count(),
        _ => token.line,
    }
}

pub fn collect_comments(file: &str, tokens: &[Token], module: &Module) -> R<Vec<Declared>> {
    let decls = Decls::of(module);
    let mut out = Vec::new();
    for (k, token) in tokens.iter().enumerate() {
        let Some(body) = token.comment() else {
            continue;
        };
        if super::super::cast::is_cast(tokens, k) {
            continue;
        }
        let start = Place::new(file, token.line, token.col + 2);
        let Some(parsed) = parse_comment(body, &start) else {
            continue;
        };
        let (annotation, at) = parsed?;
        let comment_at = token.place(file);
        if !targets_declaration(&annotation) {
            out.push(Declared {
                target: Target::Module,
                annotation,
                at,
            });
            continue;
        }
        let not_above = || {
            error(
                &comment_at,
                "this @talia: comment is not directly above a VARIABLE, CONSTANT or operator definition.",
            )
        };
        let mut end = end_line(token);
        let mut j = k + 1;
        while tokens.get(j).and_then(Token::comment).is_some() {
            if tokens[j].line > end + 1 {
                return Err(not_above());
            }
            end = end_line(&tokens[j]);
            j += 1;
        }
        let Some(next) = tokens.get(j).filter(|next| next.line == end + 1) else {
            return Err(not_above());
        };
        let word = |t: Option<&Token>| match t.map(|t| &t.tok) {
            Some(Tok::Word(word)) => Some(word.clone()),
            _ => None,
        };
        if next.is_word("RECURSIVE") {
            let name = word(tokens.get(j + 1)).unwrap_or_default();
            let line = decls
                .defs
                .iter()
                .find(|def| def.name == name)
                .map_or(String::new(), |def| format!(" (line {})", def.at.line));
            return Err(error(
                &comment_at,
                format!(
                    "put the @talia: comment above the definition of {name}{line}, not above RECURSIVE."
                ),
            ));
        }
        let keyword = ["VARIABLE", "VARIABLES", "CONSTANT", "CONSTANTS"]
            .iter()
            .any(|keyword| next.is_word(keyword));
        let target_token = match tokens.get(j + 1) {
            Some(after) if keyword && after.line == next.line => after,
            _ => next,
        };
        if let Some(target) = decls.at(target_token.line, target_token.col) {
            let item = Declared {
                target: target.clone(),
                annotation,
                at,
            };
            fits(&item, decls.def(target))?;
            out.push(item);
            continue;
        }
        if next.col == 1 {
            return Err(not_above());
        }
        let after = tokens.get(j + 1);
        let defines = after.is_some_and(|after| after.is_op("=="))
            || (after.is_some_and(|after| after.is_op("("))
                && tokens[j..]
                    .iter()
                    .take_while(|t| t.line == next.line)
                    .any(|t| t.is_op("==")));
        if let (Some(name), true) = (word(Some(next)), defines) {
            return Err(Refusal::unsupported(
                comment_at,
                &format!(
                    "a @talia: comment above the LET definition {name} (not supported for LET)"
                ),
            ));
        }
        let previous = tokens[..k].iter().rev().find(|t| t.comment().is_none());
        let bound = previous.is_some_and(|t| {
            t.is_op("\\E") || t.is_op("\\A") || t.is_op(",") || t.is_word("CHOOSE")
        }) && after.is_some_and(|after| after.is_op("\\in"));
        if let (Some(name), true) = (word(Some(next)), bound) {
            let domain = word(tokens.get(j + 2)).unwrap_or_else(|| "its domain".into());
            return Err(error(
                &comment_at,
                format!(
                    "{name} is a bound variable. Its type is the element type of {domain}. Annotate {domain}."
                ),
            ));
        }
        return Err(error(
            &comment_at,
            "a cast is written (* @talia: T *) before a single value. To declare a type, annotate the VARIABLE, operator result or CONSTANT declaration.",
        ));
    }
    Ok(out)
}

pub fn read_types_file(folder: &Path, module: &Module) -> R<Vec<Declared>> {
    let path = folder.join(format!("{}.types", module.name));
    let Ok(text) = std::fs::read_to_string(&path) else {
        return Ok(Vec::new());
    };
    let file = path.display().to_string();
    let decls = Decls::of(module);
    let mut out = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let Some(entry) = parse_entry(&file, index + 1, line) else {
            continue;
        };
        let entry = entry?;
        let Some((name, name_at)) = &entry.name else {
            out.push(Declared {
                target: Target::Module,
                annotation: entry.annotation,
                at: entry.at,
            });
            continue;
        };
        let Some(target) = decls.named(name) else {
            let m = &module.name;
            let message = if let Some((owner, _)) = name.split_once('!') {
                format!(
                    "{name} is in the module {owner}. Put its type in {owner}.types or in a comment in {owner}.tla."
                )
            } else if name
                .split_once('.')
                .is_some_and(|(op, _)| decls.def(&Target::Operator(op.to_string())).is_some())
            {
                format!(
                    "{name} is a LET definition. Annotate it with a comment above its definition."
                )
            } else {
                let names = decls
                    .items
                    .iter()
                    .map(|(_, target)| match target {
                        Target::Variable(n) | Target::Constant(n) | Target::Operator(n) => {
                            n.as_str()
                        }
                        Target::Module => "",
                    })
                    .filter(|n| !n.is_empty());
                let hint = closest(name, names)
                    .map(|known| format!(" Did you mean {known}?"))
                    .unwrap_or_default();
                let module_at = if matches!(entry.annotation, Annotation::Decreases(..)) {
                    format!(" The module is at {}.", module.at)
                } else {
                    String::new()
                };
                format!(
                    "{name} names nothing in {m}.tla. There is no VARIABLE, CONSTANT or operator {name}.{hint}{module_at}"
                )
            };
            return Err(error(name_at, message));
        };
        let item = Declared {
            target: target.clone(),
            annotation: entry.annotation,
            at: entry.at,
        };
        fits(&item, decls.def(target))?;
        out.push(item);
    }
    Ok(out)
}

pub fn merge(comments: Vec<Declared>, file: Vec<Declared>) -> R<Vec<Declared>> {
    let mut out: Vec<Declared> = Vec::new();
    for item in comments.into_iter().chain(file) {
        let twin = out
            .iter()
            .find(|known| match (&known.target, &item.target) {
                (Target::Module, Target::Module) => {
                    declared_name(&known.annotation).is_some()
                        && declared_name(&known.annotation) == declared_name(&item.annotation)
                }
                (a, b) => {
                    a == b
                        && matches!(known.annotation, Annotation::Decreases(..))
                            == matches!(item.annotation, Annotation::Decreases(..))
                }
            });
        match twin {
            None => out.push(item),
            Some(known) if matches!(item.annotation, Annotation::Decreases(..)) => {
                let Target::Operator(name) = &item.target else {
                    return Err(error(
                        &item.at,
                        "decreases belongs to an operator definition.",
                    ));
                };
                return Err(error(
                    &known.at,
                    format!(
                        "{name} has two decreases measures: {} here and {} at {}. Keep one.",
                        known.annotation, item.annotation, item.at
                    ),
                ));
            }
            Some(known) if known.annotation.to_string() == item.annotation.to_string() => {}
            Some(known) => {
                let name = match &known.target {
                    Target::Variable(n) | Target::Constant(n) | Target::Operator(n) => n.clone(),
                    Target::Module => declared_name(&known.annotation).unwrap_or_default(),
                };
                return Err(error(
                    &known.at,
                    format!(
                        "{name} has two types: {} here and {} at {}. Keep one.",
                        known.annotation, item.annotation, item.at
                    ),
                ));
            }
        }
    }
    Ok(out)
}

fn declared_name(annotation: &Annotation) -> Option<String> {
    match annotation {
        Annotation::TypeDecl(decl) => Some(decl.name.clone()),
        Annotation::None(name) => name.clone(),
        _ => None,
    }
}
