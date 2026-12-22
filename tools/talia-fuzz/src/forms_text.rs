use std::collections::BTreeMap;

use crate::mask::names_of;

pub type Files = Vec<(String, String)>;

pub const ENTRY: &str = "main.tal";
pub const HELPER: &str = "step_all";
const KEPT_NAMES: &[&str] = &["main", "behavior"];
const BUILT_IN_SPACES: &[&str] = &["map", "set", "list", "option"];

fn built_in_members(files: &Files) -> Vec<String> {
    let mut out = Vec::new();
    for (_, text) in files {
        for space in BUILT_IN_SPACES {
            for (at, _) in text.match_indices(&format!("{space}.")) {
                let before = text[..at].chars().next_back();
                if before.is_some_and(|c| is_word_char(c) || c == '.') {
                    continue;
                }
                let member: String = text[at + space.len() + 1..]
                    .chars()
                    .take_while(|c| is_word_char(*c))
                    .collect();
                out.push(member);
            }
        }
    }
    out
}

#[derive(Clone, Debug)]
pub struct TextForm {
    pub name: String,
    pub files: Files,
    pub job_prefix: String,
    pub renames: BTreeMap<String, String>,
    pub aliases: BTreeMap<String, String>,
    pub moved_under_prefix: Vec<String>,
}

impl TextForm {
    fn plain(name: &str, files: Files) -> TextForm {
        TextForm {
            name: name.to_string(),
            files,
            job_prefix: String::new(),
            renames: BTreeMap::new(),
            aliases: BTreeMap::new(),
            moved_under_prefix: Vec::new(),
        }
    }

    pub fn job_name(&self, base: &str) -> String {
        if base.starts_with('<') {
            return base.to_string();
        }
        format!("{}{}", self.job_prefix, replace_words(base, &self.renames))
    }

    pub fn moves_text(&self) -> bool {
        !matches!(self.name.as_str(), "rename" | "use_as")
    }

    pub fn text_of_base(&self, base: &str) -> String {
        replace_words(base, &self.renames)
    }

    pub fn under_instance(&self, text: &str, prefix: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut word = String::new();
        let mut before: Option<char> = None;
        for c in text.chars().chain(std::iter::once('\n')) {
            if is_word_char(c) {
                word.push(c);
                continue;
            }
            let starts_a_path = before.is_none_or(|b| b != '.');
            if starts_a_path && self.moved_under_prefix.contains(&word) {
                out.push_str(prefix);
            }
            out.push_str(&word);
            word.clear();
            out.push(c);
            before = Some(c);
        }
        out.pop();
        out
    }

    pub fn text_of_form(&self, form: &str) -> String {
        replace_words(form, &self.aliases)
    }

    pub fn job_name_in_module(&self, base: &str) -> Option<String> {
        let stem = self.name.split_once('@')?.1;
        let (path, last) = match base.rsplit_once('.') {
            Some((path, last)) => (format!("{path}."), last),
            None => (String::new(), base),
        };
        Some(format!("{path}{stem}.{last}"))
    }
}

fn is_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

pub fn replace_words(text: &str, map: &BTreeMap<String, String>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        match map.get(word.as_str()) {
            Some(new) => out.push_str(new),
            None => out.push_str(word),
        }
        word.clear();
    };
    for c in text.chars() {
        if is_word_char(c) {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

struct Block {
    start: usize,
    end: usize,
    open: usize,
}

fn blocks(text: &str, head: &str) -> Vec<Block> {
    let mut out = Vec::new();
    let mut at = 0;
    for line in text.split_inclusive('\n') {
        let line_start = at;
        at += line.len();
        if !line.starts_with(head) || out.last().is_some_and(|b: &Block| b.end > line_start) {
            continue;
        }
        let Some(open) = line.find('{').map(|i| line_start + i) else {
            continue;
        };
        let mut depth = 0usize;
        let mut end = None;
        for (i, c) in text[open..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(open + i + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(end) = end {
            out.push(Block {
                start: line_start,
                end,
                open,
            });
        }
    }
    out
}

fn entry(files: &Files) -> &str {
    &files
        .iter()
        .find(|(path, _)| path == ENTRY)
        .expect("an entry file")
        .1
}

fn with_file(files: &Files, path: &str, text: String) -> Files {
    let mut out: Files = files.iter().filter(|(p, _)| p != path).cloned().collect();
    out.push((path.to_string(), text));
    out.sort_by_key(|(p, _)| (p != ENTRY, p.clone()));
    out
}

pub fn rename(files: &Files) -> TextForm {
    let members = built_in_members(files);
    let renames: BTreeMap<String, String> = names_of(files)
        .into_iter()
        .filter(|name| !KEPT_NAMES.contains(&name.as_str()) && !members.contains(name))
        .map(|name| {
            let new = if name.starts_with(|c: char| c.is_ascii_uppercase()) {
                format!("{name}Q")
            } else {
                format!("{name}_q")
            };
            (name, new)
        })
        .collect();
    let renamed = files
        .iter()
        .map(|(path, text)| {
            let stem = path.trim_end_matches(".tal");
            let path = match renames.get(stem) {
                Some(new) if path != ENTRY => format!("{new}.tal"),
                _ => path.clone(),
            };
            (path, replace_words(text, &renames))
        })
        .collect();
    TextForm {
        name: "rename".into(),
        files: renamed,
        job_prefix: String::new(),
        renames,
        aliases: BTreeMap::new(),
        moved_under_prefix: Vec::new(),
    }
}

fn step_to_helper(text: &str) -> Option<String> {
    let found = blocks(text, "step {");
    let [step] = found.as_slice() else {
        return None;
    };
    let body = &text[step.open + 1..step.end - 1];
    Some(format!(
        "{}pub action {HELPER} {{{body}}}\n\nstep {{ {HELPER} }}{}",
        &text[..step.start],
        &text[step.end..]
    ))
}

pub fn helper(files: &Files) -> Option<TextForm> {
    let mut changed = false;
    let out = files
        .iter()
        .map(|(path, text)| match step_to_helper(text) {
            Some(new) => {
                changed = true;
                (path.clone(), new)
            }
            None => (path.clone(), text.clone()),
        })
        .collect();
    changed.then(|| TextForm::plain("choose_helper", out))
}

pub fn declared_names(text: &str) -> Vec<String> {
    const HEADS: [&str; 8] = [
        "state ",
        "inst ",
        "action ",
        "invariant ",
        "temporal ",
        "reach ",
        "fn ",
        "const ",
    ];
    let mut names = Vec::new();
    for line in text.lines() {
        let line = line.strip_prefix("pub ").unwrap_or(line);
        let Some(rest) = HEADS.iter().find_map(|head| line.strip_prefix(head)) else {
            continue;
        };
        let name: String = rest.chars().take_while(|c| is_word_char(*c)).collect();
        if !name.is_empty() && !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

fn only_allows_deadlock(text: &str) -> bool {
    let specs = blocks(text, "spec ");
    let [spec] = specs.as_slice() else {
        return false;
    };
    let body: Vec<&str> = text[spec.open + 1..spec.end - 1]
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    text[spec.start..spec.open].trim() == "spec main" && body.iter().all(|l| *l == "allow Deadlock")
}

pub fn wrap(files: &Files) -> Option<TextForm> {
    let text = entry(files);
    let words = ["\nscenario ", "\nparam ", "\npub param ", "\nconst "];
    if !only_allows_deadlock(text) || words.iter().any(|w| text.contains(w)) {
        return None;
    }
    if files.iter().any(|(path, _)| path == "inner.tal") {
        return None;
    }
    let inner = step_to_helper(text)?.replace("spec main {", "spec behavior {");
    let allow = if text.contains("allow Deadlock") {
        "  allow Deadlock\n"
    } else {
        ""
    };
    let outer = format!(
        "use inner\n\ninst w = inner()\n\nstep {{ w.{HELPER} }}\n\nspec main {{\n{allow}}}\n"
    );
    let files = with_file(&with_file(files, "inner.tal", inner), ENTRY, outer);
    Some(TextForm {
        name: "wrap".into(),
        files,
        job_prefix: "w.".into(),
        renames: BTreeMap::new(),
        aliases: BTreeMap::new(),
        moved_under_prefix: declared_names(text),
    })
}

pub fn alias(files: &Files) -> Option<TextForm> {
    let mut changed = false;
    let mut aliases = BTreeMap::new();
    let out = files
        .iter()
        .map(|(path, text)| {
            let mut new = text.clone();
            for line in text.lines() {
                let Some(module) = line.strip_prefix("use ") else {
                    continue;
                };
                if !module.chars().all(is_word_char) || module.is_empty() {
                    continue;
                }
                changed = true;
                aliases.insert(format!("{module}_al"), module.to_string());
                new = new.replace(
                    &format!("{line}\n"),
                    &format!("use {module} as {module}_al\n"),
                );
                new = new.replace(&format!("= {module}("), &format!("= {module}_al("));
            }
            (path.clone(), new)
        })
        .collect();
    changed.then(|| TextForm {
        aliases,
        ..TextForm::plain("use_as", out)
    })
}

fn declared_in(types: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in types.lines() {
        let line = line
            .trim()
            .trim_start_matches("pub ")
            .trim_start_matches("type ");
        let name: String = line.chars().take_while(|c| is_word_char(*c)).collect();
        if !name.is_empty() && !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

fn split_types(text: &str) -> Option<(String, String)> {
    let found = blocks(text, "type ");
    let count = text
        .lines()
        .filter(|line| line.starts_with("type "))
        .count();
    if found.is_empty() || found.len() != count {
        return None;
    }
    let mut types = String::new();
    let mut rest = String::new();
    let mut at = 0;
    for block in &found {
        rest.push_str(&text[at..block.start]);
        types.push_str(&text[block.start..block.end]);
        types.push_str("\n\n");
        at = (block.end + 1).min(text.len());
    }
    rest.push_str(&text[at..]);
    Some((
        types.trim_end().to_string() + "\n",
        rest.trim_start_matches('\n').to_string(),
    ))
}

pub const USE_STYLES: [&str; 3] = ["star", "names", "qualified"];

pub fn types_module(files: &Files, style: &str) -> Option<TextForm> {
    if files.iter().any(|(path, _)| path == "type_defs.tal") {
        return None;
    }
    let (types, rest) = split_types(entry(files))?;
    let names = declared_in(&types);
    let (line, rest) = match style {
        "star" => ("use type_defs *".to_string(), rest),
        "names" => (format!("use type_defs {{ {} }}", names.join(", ")), rest),
        _ => {
            let first_word =
                |line: &str| -> String { line.chars().take_while(|c| is_word_char(*c)).collect() };
            let type_names: Vec<String> = types
                .lines()
                .filter_map(|line| line.strip_prefix("type "))
                .map(first_word)
                .collect();
            let is_constructor = |name: &String| {
                types.lines().any(|line| {
                    !line.starts_with("type ") && first_word(line.trim_start()) == *name
                })
            };
            let (imported, qualified): (Vec<String>, Vec<String>) = names
                .iter()
                .cloned()
                .partition(|name| !type_names.contains(name) || is_constructor(name));
            if qualified.is_empty() {
                return None;
            }
            let map = qualified
                .iter()
                .map(|name| (name.clone(), format!("type_defs.{name}")))
                .collect();
            let line = if imported.is_empty() {
                "use type_defs".to_string()
            } else {
                format!("use type_defs {{ {} }}", imported.join(", "))
            };
            (line, replace_words(&rest, &map))
        }
    };
    let main = format!("{line}\n{rest}");
    let main = if rest.starts_with("use ") {
        main
    } else {
        format!("{line}\n\n{rest}")
    };
    let files = with_file(&with_file(files, "type_defs.tal", types), ENTRY, main);
    Some(TextForm::plain(&format!("types_module_{style}"), files))
}

fn state_names(text: &str) -> Option<Vec<String>> {
    let mut names = Vec::new();
    for line in text.lines() {
        let Some(rest) = line
            .strip_prefix("pub state ")
            .or_else(|| line.strip_prefix("state "))
        else {
            continue;
        };
        let name: String = rest.chars().take_while(|c| is_word_char(*c)).collect();
        if !rest[name.len()..].starts_with(':') {
            return None;
        }
        names.push(name);
    }
    (!names.is_empty()).then_some(names)
}

pub fn levels(files: &Files) -> Vec<String> {
    files
        .iter()
        .filter(|(_, text)| blocks(text, "step {").len() == 1 && text.contains("\ninit {"))
        .map(|(path, _)| path.clone())
        .collect()
}

fn instance_states(files: &Files, text: &str, prefix: &str, depth: usize) -> Option<Vec<String>> {
    let mut out = Vec::new();
    for line in text.lines().filter(|line| line.starts_with("inst ")) {
        let rest = &line["inst ".len()..];
        let name: String = rest.chars().take_while(|c| is_word_char(*c)).collect();
        if line.contains(" maps {") {
            continue;
        }
        if !rest[name.len()..].starts_with(" = ") || !line.ends_with("()") || depth > 0 {
            return None;
        }
        let module: String = rest[name.len() + 3..]
            .chars()
            .take_while(|c| is_word_char(*c))
            .collect();
        let inner = &files.iter().find(|(p, _)| *p == format!("{module}.tal"))?.1;
        for state in state_names(inner).unwrap_or_default() {
            out.push(format!("{prefix}{name}.{state}"));
        }
        out.extend(instance_states(
            files,
            inner,
            &format!("{prefix}{name}."),
            depth + 1,
        )?);
    }
    Some(out)
}

pub fn refine_self(files: &Files, path: &str) -> Option<TextForm> {
    let text = &files.iter().find(|(p, _)| p == path)?.1;
    if text
        .lines()
        .any(|line| line.starts_with("param ") || line.starts_with("pub param "))
    {
        return None;
    }
    let stem = path.trim_end_matches(".tal");
    let (abs, types) = (format!("{stem}_abs"), format!("{stem}_types"));
    let mut states = state_names(text)?;
    states.extend(instance_states(files, text, "", 0)?);
    if blocks(text, "spec ").len() != 1 || !text.contains("\ninit {") {
        return None;
    }
    let (shared, body) = match split_types(text) {
        Some((types_text, rest)) => (Some(types_text), rest),
        None if text.lines().any(|line| line.starts_with("type ")) => return None,
        None => (None, text.clone()),
    };
    let uses = if shared.is_some() {
        format!("use {types} *\n")
    } else {
        String::new()
    };
    let abstract_text = format!("{uses}{}", body.replace("spec main {", "spec behavior {"));
    let mapping: String = states.iter().map(|s| format!("  {s} = {s}\n")).collect();
    let instance = format!("\ninst target = {abs}() maps {{\n{mapping}}}\n\ninit {{");
    let mut concrete = body.replacen("\ninit {", &instance, 1);
    let spec = blocks(&concrete, "spec ").remove(0);
    concrete.insert_str(spec.open + 1, "\n  refines target");
    let gap = if concrete.starts_with("use ") {
        ""
    } else {
        "\n"
    };
    let concrete = format!("{uses}use {abs}\n{gap}{concrete}");
    let mut out = with_file(files, &format!("{abs}.tal"), abstract_text);
    if let Some(types_text) = shared {
        out = with_file(&out, &format!("{types}.tal"), types_text);
    }
    out = with_file(&out, path, concrete);
    Some(TextForm {
        moved_under_prefix: declared_names(text),
        ..TextForm::plain(&format!("refines_self@{stem}"), out)
    })
}

pub fn forms(files: &Files) -> Vec<TextForm> {
    let mut out = vec![rename(files)];
    out.extend(helper(files));
    out.extend(wrap(files));
    out.extend(alias(files));
    for style in USE_STYLES {
        out.extend(types_module(files, style));
    }
    for level in levels(files) {
        out.extend(refine_self(files, &level));
    }
    out
}

pub const KINDS: [&str; 8] = [
    "rename",
    "choose_helper",
    "wrap",
    "use_as",
    "types_module_star",
    "types_module_names",
    "types_module_qualified",
    "refines_self",
];

pub fn kind(name: &str) -> &str {
    name.split('@').next().unwrap_or(name)
}
