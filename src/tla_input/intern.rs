use super::cfg::{self, Cfg, Constant, Value};
use super::lexer::{self, Tok, Token};
use super::semantic::{SourceEntry, StandardArchive};
use super::sources::{self, Origin};
use super::{Place, Refusal};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

pub const START: &[&str] = &[
    "'",
    "-",
    "+",
    "=",
    "/\\",
    "\\/",
    "ENABLED",
    "UNCHANGED",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "#",
    "\\in",
    "\\cup",
    "..",
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
];

const AFTER_PARSE: &[&str] = &["SF_", "WF_", "LAMBDA"];

pub struct Order {
    names: Vec<String>,
    rank: HashMap<String, usize>,
    cfg: usize,
    unplaced: BTreeSet<String>,
    comparable: BTreeSet<String>,
    pub parsed: Vec<String>,
    pub semantic: Vec<String>,
}

impl Order {
    pub fn names(&self) -> &[String] {
        &self.names
    }

    pub fn rank(&self, name: &str) -> Result<usize, String> {
        match self.rank.get(name) {
            Some(&rank) if rank < self.cfg => Ok(rank),
            _ if self.unplaced.contains(name) => Err(format!(
                "TLC meets the name {name} at a place that was not measured"
            )),
            _ if !identifier(name) => Err(format!(
                "the string {name:?} is not an identifier, and TLC's place for it was not measured"
            )),
            Some(&rank) => Ok(rank),
            None => Err(format!(
                "the string {name:?} is not written in the spec or the cfg; TLC makes it while it runs"
            )),
        }
    }

    pub fn compared(&self) -> Vec<&str> {
        self.names
            .iter()
            .filter(|name| self.comparable.contains(*name))
            .map(String::as_str)
            .collect()
    }

    fn meet(&mut self, name: &str) {
        if !self.rank.contains_key(name) {
            self.rank.insert(name.to_string(), self.names.len());
            self.names.push(name.to_string());
        }
    }
}

fn identifier(name: &str) -> bool {
    name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && name.chars().any(|c| c.is_ascii_alphabetic())
}

pub fn cfg_values(cfg: &Cfg) -> Vec<String> {
    let mut lines: Vec<(&Place, &Value)> = cfg
        .constants
        .iter()
        .filter_map(|constant| match constant {
            Constant::Value(_, value, at) => Some((at, value)),
            Constant::Replace(..) => None,
        })
        .chain(
            cfg.scoped_values
                .iter()
                .map(|(_, _, value, at)| (at, value)),
        )
        .collect();
    lines.sort_by_key(|(at, _)| (at.line, at.col));
    let mut out = Vec::new();
    for (_, value) in lines {
        values_in_order(value, &mut out);
    }
    out
}

fn cfg_strings(cfg: &Cfg) -> BTreeSet<String> {
    fn walk(value: &Value, out: &mut BTreeSet<String>) {
        match value {
            Value::Str(text) => {
                out.insert(text.clone());
            }
            Value::Set(items) | Value::Tuple(items) => {
                items.iter().for_each(|item| walk(item, out))
            }
            Value::Model(_) | Value::Int(_) | Value::Bool(_) => {}
        }
    }
    let mut out = BTreeSet::new();
    for constant in &cfg.constants {
        if let Constant::Value(_, value, _) = constant {
            walk(value, &mut out);
        }
    }
    for (_, _, value, _) in &cfg.scoped_values {
        walk(value, &mut out);
    }
    out
}

fn values_in_order(value: &Value, out: &mut Vec<String>) {
    match value {
        Value::Model(name) | Value::Str(name) => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        Value::Set(items) | Value::Tuple(items) => {
            for item in items {
                values_in_order(item, out);
            }
        }
        Value::Int(_) | Value::Bool(_) => {}
    }
}

fn unmeasured_targets(cfg: &Cfg) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for constant in &cfg.constants {
        if let Constant::Replace(_, target, _) = constant {
            out.insert(target.clone());
        }
    }
    for (_, _, target, _) in &cfg.scoped {
        out.insert(target.clone());
    }
    let single = [&cfg.specification, &cfg.symmetry, &cfg.view, &cfg.alias];
    for (name, _) in single.into_iter().flatten() {
        out.insert(name.clone());
    }
    for list in [
        &cfg.properties,
        &cfg.constraints,
        &cfg.action_constraints,
        &cfg.postconditions,
    ] {
        out.extend(list.iter().map(|(name, _)| name.clone()));
    }
    out
}

struct Parsed {
    name: String,
    met: Vec<String>,
    strings: Vec<String>,
    fields: Vec<String>,
    extends: Vec<String>,
    instances: Vec<String>,
}

fn parse(file: &str, text: &str) -> Result<Parsed, Refusal> {
    let tokens = lexer::lex(file, text)?;
    let at = |token: &Token| Place::new(file, token.line, token.col);
    let start = tokens
        .windows(2)
        .position(|pair| pair[0].tok == Tok::Dashes && pair[1].is_word("MODULE"))
        .ok_or_else(|| Refusal::syntax(Place::new(file, 1, 1), "no module header"))?;
    let body = &tokens[start + 2..];
    let Some(Tok::Word(name)) = body.first().map(|token| &token.tok) else {
        return Err(Refusal::syntax(at(&tokens[start]), "no module name"));
    };
    let mut parsed = Parsed {
        name: name.clone(),
        met: Vec::new(),
        strings: Vec::new(),
        fields: Vec::new(),
        extends: Vec::new(),
        instances: Vec::new(),
    };
    let mut ended = false;
    for (index, token) in body.iter().enumerate() {
        match &token.tok {
            Tok::Equals => {
                ended = true;
                if body[index + 1..]
                    .iter()
                    .any(|later| later.is_word("MODULE"))
                {
                    return Err(Refusal::unsupported(
                        at(token),
                        "a file with several modules, which the pinned 1.8 build of TLC reads: TLC 1.7.4's order of names is not known for it",
                    ));
                }
                break;
            }
            Tok::Word(word) if word == "MODULE" => {
                return Err(Refusal::unsupported(
                    at(token),
                    "a module inside a module: TLC's order of names is not known for it",
                ));
            }
            Tok::Word(word) => {
                parsed.met.push(word.clone());
                let op = |offset: isize, text: &str| {
                    index
                        .checked_add_signed(offset)
                        .and_then(|at| body.get(at))
                        .is_some_and(|token| token.is_op(text))
                };
                if op(-1, ".") || op(1, "|->") || (op(1, ":") && (op(-1, "[") || op(-1, ","))) {
                    parsed.fields.push(word.clone());
                }
                let next = |offset: usize| match body.get(index + offset).map(|t| &t.tok) {
                    Some(Tok::Word(name)) => Some(name.clone()),
                    _ => None,
                };
                if word == "INSTANCE" {
                    parsed.instances.extend(next(1));
                } else if word == "EXTENDS" {
                    let mut offset = 1;
                    while let Some(name) = next(offset) {
                        parsed.extends.push(name);
                        if !body.get(index + offset + 1).is_some_and(|t| t.is_op(",")) {
                            break;
                        }
                        offset += 2;
                    }
                }
            }
            Tok::Number(value) => parsed.met.push(value.to_string()),
            Tok::Op(op) => parsed.met.push(op.clone()),
            Tok::Fair(strong) => parsed.met.push(if *strong { "SF_" } else { "WF_" }.into()),
            Tok::Str(value) => parsed.strings.push(value.clone()),
            Tok::Sub | Tok::Dashes | Tok::Comment(_) | Tok::BlockComment(_) => {}
        }
    }
    if !ended {
        return Err(Refusal::syntax(at(&tokens[start]), "no end line ===="));
    }
    Ok(parsed)
}

fn text_of(
    folder: &Path,
    library: Option<&Path>,
    name: &str,
    how: &str,
    place: &Place,
) -> Result<(String, String), Refusal> {
    let standard = match StandardArchive::reference().entry {
        SourceEntry::Resources { modules, .. } => modules.into_iter().find(|m| m.name == name),
        SourceEntry::Directory(_) => None,
    };
    if let Some(standard) = standard {
        if folder.join(format!("{name}.tla")).is_file() {
            return Err(Refusal::unsupported(
                place.clone(),
                &format!(
                    "{how} {name}: a file of the spec folder named like a standard module of TLC; TLC's order of names is not known for it"
                ),
            ));
        }
        if let Some(path) = library
            .map(|library| library.join(format!("{name}.tla")))
            .filter(|path| path.is_file())
        {
            let file = path.display().to_string();
            let text = std::fs::read_to_string(&path)
                .map_err(|error| Refusal::syntax(Place::new(&file, 1, 1), &error.to_string()))?;
            return Ok((file, text));
        }
        let text = String::from_utf8(standard.bytes.to_vec())
            .map_err(|error| Refusal::syntax(place.clone(), &error.to_string()))?;
        return Ok((standard.identity, text));
    }
    let source = sources::find(folder, name, how, place)?;
    if matches!(source.origin, Origin::Embedded) || source.select.is_some() {
        return Err(Refusal::unsupported(
            place.clone(),
            &format!(
                "{how} {name}: a later module of the same file, which the pinned 1.8 build of TLC reads: TLC 1.7.4's order of names is not known for it"
            ),
        ));
    }
    Ok((source.file, source.text))
}

pub fn of_files(tla: &Path, cfg_path: &Path) -> Result<Order, Refusal> {
    of_files_with(tla, cfg_path, sources::library_folder().as_deref())
}

pub fn of_files_with(
    tla: &Path,
    cfg_path: &Path,
    library: Option<&Path>,
) -> Result<Order, Refusal> {
    let cfg_file = cfg_path.display().to_string();
    let cfg_text = std::fs::read_to_string(cfg_path)
        .map_err(|error| Refusal::syntax(Place::new(&cfg_file, 1, 1), &error.to_string()))?;
    let cfg = cfg::parse(&cfg_file, &cfg_text)?;
    let root = sources::root(tla)?;
    let folder = tla.parent().unwrap_or(Path::new("."));
    of_texts(&cfg, &root.file, &root.text, &|name, how, place| {
        text_of(folder, library, name, how, place)
    })
}

type Resolve<'r> = dyn Fn(&str, &str, &Place) -> Result<(String, String), Refusal> + 'r;

fn of_texts(cfg: &Cfg, file: &str, text: &str, resolve: &Resolve) -> Result<Order, Refusal> {
    let mut order = Order {
        names: Vec::new(),
        rank: HashMap::new(),
        cfg: 0,
        unplaced: unmeasured_targets(cfg),
        comparable: cfg_strings(cfg),
        parsed: Vec::new(),
        semantic: Vec::new(),
    };
    for name in cfg_values(cfg) {
        order.meet(&name);
    }
    order.cfg = order.names.len();
    for name in START {
        order.meet(name);
    }
    let mut modules = vec![(parse(file, text)?, Place::new(file, 1, 1))];
    loop {
        let read = |name: &String| modules.iter().any(|(module, _)| &module.name == name);
        let named = |pick: fn(&Parsed) -> &Vec<String>| {
            modules.iter().find_map(|(module, at)| {
                pick(module)
                    .iter()
                    .find(|name| !read(name))
                    .map(|name| (name.clone(), at.clone()))
            })
        };
        let next = named(|module| &module.extends)
            .map(|(name, at)| (name, at, "EXTENDS"))
            .or_else(|| named(|module| &module.instances).map(|(name, at)| (name, at, "INSTANCE")));
        let Some((name, at, how)) = next else { break };
        let (file, text) = resolve(&name, how, &at)?;
        let parsed = parse(&file, &text)?;
        if parsed.name != name {
            return Err(Refusal::unsupported(
                at,
                &format!("{how} {name}: the file holds the module {}", parsed.name),
            ));
        }
        modules.push((parsed, Place::new(&file, 1, 1)));
    }
    for (module, _) in &modules {
        order.comparable.extend(module.fields.iter().cloned());
        order.comparable.extend(module.strings.iter().cloned());
        order.parsed.push(module.name.clone());
        for name in &module.met {
            order.meet(name);
        }
    }
    for name in AFTER_PARSE {
        order.unplaced.insert((*name).to_string());
        order.meet(name);
    }
    let by_name: HashMap<&str, &Parsed> = modules
        .iter()
        .map(|(module, _)| (module.name.as_str(), module))
        .collect();
    post_order(&modules[0].0.name, &by_name, &mut order.semantic);
    for name in order.semantic.clone() {
        for string in &by_name[name.as_str()].strings {
            order.meet(string);
        }
    }
    Ok(order)
}

fn post_order(name: &str, modules: &HashMap<&str, &Parsed>, out: &mut Vec<String>) {
    if out.iter().any(|done| done == name) {
        return;
    }
    let module = modules[name];
    for dependency in module.extends.iter().chain(&module.instances) {
        post_order(dependency, modules, out);
    }
    if !out.iter().any(|done| done == name) {
        out.push(name.to_string());
    }
}

#[cfg(test)]
mod tests;
