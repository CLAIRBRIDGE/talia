//! Rewrite tests on repository models: the rewrites that apply to a
//! single-file model as text. Names renamed; types moved to a module; types,
//! constants and fns that need nothing else moved to a library file.

use std::collections::BTreeSet;

use crate::generated::{
    harness::*,
    printer::{self, TokenKind},
    rewrite::{check_native, compare},
};

pub struct SeedModel {
    pub name: String,
    pub text: String,
}

/// Single-file repository models: no project `use`, no `inst`.
pub fn seed_models() -> Vec<SeedModel> {
    let filter = std::env::var("TALIA_GEN_SEED_FILTER").unwrap_or_default();
    crate::generated::fuzz::repository_sources()
        .into_iter()
        .filter(|(name, _)| name.contains(&filter))
        .filter(|(name, text)| {
            let Ok(module) = talia::parser::parse_module(name, text) else {
                return false;
            };
            module.instances.is_empty()
                && module.uses.iter().all(|u| u.path.starts_with("talia:"))
                && !module.declarations.is_empty()
        })
        .map(|(name, text)| SeedModel { name, text })
        .collect()
}

struct Chunk {
    start: usize,
    end: usize,
    keyword: String,
    name: String,
}

/// Top-level declarations by text range: each starts at a line-initial
/// declaration keyword outside brackets and runs to the next one.
fn chunks(text: &str) -> Vec<Chunk> {
    let tokens = printer::lex(text);
    let mut starts: Vec<(usize, usize)> = Vec::new();
    let mut offset = 0;
    let mut depth: i64 = 0;
    let mut line_start = true;
    for (i, token) in tokens.iter().enumerate() {
        match token.kind {
            TokenKind::Space => {
                if token.text.contains('\n') {
                    line_start = true;
                }
            }
            TokenKind::Comment => {}
            _ => {
                if depth == 0
                    && line_start
                    && token.kind == TokenKind::Ident
                    && printer::DECLARATION_KEYWORDS.contains(&token.text.as_str())
                {
                    starts.push((offset, i));
                }
                match token.text.as_str() {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth -= 1,
                    _ => {}
                }
                line_start = false;
            }
        }
        offset += token.text.len();
    }
    let mut out = Vec::new();
    for (n, (start, index)) in starts.iter().enumerate() {
        let end = starts.get(n + 1).map_or(text.len(), |(s, _)| *s);
        let words: Vec<&str> = tokens[*index..]
            .iter()
            .filter(|t| t.kind == TokenKind::Ident)
            .map(|t| t.text.as_str())
            .take(4)
            .collect();
        let rest: Vec<&str> = words
            .iter()
            .copied()
            .skip_while(|w| matches!(*w, "pub" | "env"))
            .collect();
        let keyword = rest.first().copied().unwrap_or("").to_string();
        let name = if matches!(keyword.as_str(), "init" | "step") {
            keyword.clone()
        } else {
            rest.get(1).copied().unwrap_or("").to_string()
        };
        out.push(Chunk {
            start: *start,
            end,
            keyword,
            name,
        });
    }
    out
}

fn remove_chunks(text: &str, chunks: &[&Chunk]) -> String {
    let mut out = String::new();
    let mut at = 0;
    let mut sorted: Vec<&&Chunk> = chunks.iter().collect();
    sorted.sort_by_key(|c| c.start);
    for c in sorted {
        out.push_str(&text[at..c.start]);
        at = c.end;
    }
    out.push_str(&text[at..]);
    out
}

fn use_lines(text: &str) -> String {
    chunks(text)
        .iter()
        .filter(|c| c.keyword == "use")
        .map(|c| text[c.start..c.end].trim_end().to_string() + "\n")
        .collect()
}

/// Types into `gen_types.tal`: the types that read only types that move with them.
fn type_module(text: &str, module: &talia::parser::Module) -> Option<Vec<(String, String)>> {
    split_kinds(text, module, &["type"], "gen_types")
}

/// Types, and constants and fns that read only moved names, into `gen_lib.tal`.
fn split(text: &str, module: &talia::parser::Module) -> Option<Vec<(String, String)>> {
    split_kinds(text, module, &["type", "const", "fn"], "gen_lib")
}

fn split_kinds(
    text: &str,
    module: &talia::parser::Module,
    kinds: &[&str],
    lib_name: &str,
) -> Option<Vec<(String, String)>> {
    use talia::ast::DeclKind;
    let all = chunks(text);
    let mut declared: BTreeSet<String> = BTreeSet::new();
    let mut type_names: BTreeSet<String> = BTreeSet::new();
    for d in &module.declarations {
        declared.insert(d.name.clone());
        match &d.kind {
            DeclKind::Enum(ctors) => {
                type_names.insert(d.name.clone());
                for c in ctors {
                    declared.insert(c.clone());
                    type_names.insert(c.clone());
                }
            }
            DeclKind::Record { constructor, .. } => {
                type_names.insert(d.name.clone());
                declared.insert(constructor.clone());
                type_names.insert(constructor.clone());
            }
            DeclKind::Message(ctors) => {
                type_names.insert(d.name.clone());
                for c in ctors {
                    declared.insert(c.name.clone());
                    type_names.insert(c.name.clone());
                }
            }
            _ => {}
        }
    }
    // A chunk moves only when every declared name that its text mentions moves with it (a token reading, so a name
    // inside a comprehension or a range bound counts too). A type that reads a `param` stays in the main file.
    let own: std::collections::BTreeMap<String, BTreeSet<String>> = module
        .declarations
        .iter()
        .map(|d| {
            let mut names = BTreeSet::from([d.name.clone()]);
            match &d.kind {
                DeclKind::Enum(ctors) => names.extend(ctors.iter().cloned()),
                DeclKind::Record { constructor, .. } => {
                    names.insert(constructor.clone());
                }
                DeclKind::Message(ctors) => names.extend(ctors.iter().map(|c| c.name.clone())),
                _ => {}
            }
            (d.name.clone(), names)
        })
        .collect();
    let mentions = |c: &Chunk| -> BTreeSet<String> {
        let own_names = own.get(&c.name).cloned().unwrap_or_default();
        printer::lex(&text[c.start..c.end])
            .iter()
            .filter(|t| t.kind == TokenKind::Ident && declared.contains(&t.text))
            .map(|t| t.text.clone())
            .filter(|n| !own_names.contains(n))
            .collect()
    };
    let mut movable: BTreeSet<String> = all
        .iter()
        .filter(|c| kinds.contains(&c.keyword.as_str()))
        .map(|c| c.name.clone())
        .collect();
    loop {
        let before = movable.len();
        let keep: BTreeSet<String> = all
            .iter()
            .filter(|c| movable.contains(&c.name))
            .filter(|c| {
                mentions(c).iter().all(|r| {
                    movable.contains(r)
                        || own
                            .iter()
                            .any(|(owner, names)| movable.contains(owner) && names.contains(r))
                })
            })
            .map(|c| c.name.clone())
            .collect();
        movable = keep;
        if movable.len() == before {
            break;
        }
    }
    let moved: Vec<&Chunk> = all
        .iter()
        .filter(|c| {
            matches!(c.keyword.as_str(), "type" | "const" | "fn") && movable.contains(&c.name)
        })
        .collect();
    if moved.is_empty() {
        return None;
    }
    let lib = if kinds.len() > 1 {
        use_lines(text)
    } else {
        String::new()
    } + &moved
        .iter()
        .map(|c| &text[c.start..c.end])
        .collect::<String>();
    let main = printer::use_all_line(lib_name) + &remove_chunks(text, &moved);
    Some(vec![
        ("main.tal".into(), main),
        (format!("{lib_name}.tal"), lib),
    ])
}

/// The words that open a clause of a `spec` (`view NAME`, `check NAME`, ...). They are not reserved, so a model can
/// name a value `view`; a token rename cannot tell the clause from the name, so such a name keeps its spelling.
const SPEC_CLAUSE_WORDS: [&str; 9] = [
    "view",
    "check",
    "expect",
    "allow",
    "run",
    "symmetric",
    "fair",
    "constraint",
    "scenario",
];

/// Every declared name renamed, as tokens.
fn rename(text: &str, module: &talia::parser::Module) -> String {
    use talia::ast::DeclKind;
    let mut names: BTreeSet<String> = BTreeSet::new();
    for d in &module.declarations {
        if !matches!(
            d.kind,
            DeclKind::Init(_) | DeclKind::Step(_) | DeclKind::Assume(_)
        ) {
            names.insert(d.name.clone());
        }
        match &d.kind {
            DeclKind::Enum(ctors) => names.extend(ctors.iter().cloned()),
            DeclKind::Record {
                constructor,
                fields,
            } => {
                names.insert(constructor.clone());
                names.extend(fields.iter().map(|f| f.name.clone()));
            }
            DeclKind::Message(ctors) => {
                for c in ctors {
                    names.insert(c.name.clone());
                    names.extend(c.fields.iter().map(|f| f.name.clone()));
                }
            }
            _ => {}
        }
    }
    names.retain(|n| {
        !printer::RESERVED.contains(&n.as_str())
            && !printer::LIBRARY_FUNCTIONS.contains(&n.as_str())
            && !printer::KEYWORDS.contains(&n.as_str())
            && !SPEC_CLAUSE_WORDS.contains(&n.as_str())
    });
    let tokens = printer::lex(text);
    let mut out = String::new();
    for (i, token) in tokens.iter().enumerate() {
        let after_namespace = i >= 2
            && tokens[i - 1].text == "."
            && printer::LIBRARY_NAMESPACES.contains(&tokens[i - 2].text.as_str());
        if token.kind == TokenKind::Ident && names.contains(&token.text) && !after_namespace {
            out.push_str(&printer::renamed(&token.text));
        } else {
            out.push_str(&token.text);
        }
    }
    out
}

/// The base model's own problem: a crash.
pub fn base_signature(base: &Outcome) -> Option<String> {
    match base {
        Outcome::Crash(sig) => Some(format!("crash in base: {sig}")),
        _ => None,
    }
}

/// Checks one rewritten form (`rename`, `type_module`, `split_star`) and
/// compares it with the base outcome.
pub fn check_form(
    cfg: &Config,
    dir: &std::path::Path,
    base: &Outcome,
    name: &str,
    files: &[(String, String)],
    renames: bool,
) -> (Outcome, Vec<(String, String)>) {
    let outcome = check_native(cfg, &dir.join(name), files);
    let problems = compare(base, &outcome, name, renames);
    (outcome, problems)
}

pub fn run_model(cfg: &Config, index: usize, seed: &SeedModel, stats: &Stats, findings: &Findings) {
    let Ok(module) = talia::parser::parse_module(&seed.name, &seed.text) else {
        return;
    };
    let dir = cfg.work.join(format!("model{index}"));
    let base_files = vec![("main.tal".to_string(), seed.text.clone())];
    let base = check_native(cfg, &dir.join("base"), &base_files);
    stats.add("native runs", 1);
    match &base {
        Outcome::Report(..) => stats.add("models accepted", 1),
        Outcome::Rejected(_) => {
            stats.add("models rejected (not seeds)", 1);
            let _ = std::fs::remove_dir_all(&dir);
            return;
        }
        Outcome::Hang => {
            stats.add("models too slow (skipped)", 1);
            let _ = std::fs::remove_dir_all(&dir);
            return;
        }
        Outcome::Crash(_) => {}
    }
    if let Outcome::Report(jobs, _) = &base
        && jobs.iter().any(|j| j.actual == "Timeout")
    {
        stats.add("models too slow (skipped)", 1);
        let _ = std::fs::remove_dir_all(&dir);
        return;
    }
    if seed.name.contains("name_order/") {
        stats.add(
            "models kept as base only (their verdict depends on the order of names)",
            1,
        );
        let _ = std::fs::remove_dir_all(&dir);
        return;
    }
    let mut forms: Vec<(&str, Vec<(String, String)>, bool)> = vec![(
        "rename",
        vec![("main.tal".into(), rename(&seed.text, &module))],
        true,
    )];
    if let Some(files) = type_module(&seed.text, &module) {
        forms.push(("type_module", files, false));
    }
    if let Some(files) = split(&seed.text, &module) {
        forms.push(("split_star", files, false));
    }
    let mut found = 0;
    if let Some(signature) = base_signature(&base) {
        found += 1;
        findings.add(
            cfg,
            Finding {
                seed: index as u64,
                form: "base".into(),
                signature,
                detail: seed.name.clone(),
                files: base_files.clone(),
                base: vec![],
                command: format!("{} check main.tal --engine native", talia_bin()),
                extra: vec![seed.name.clone()],
            },
        );
    }
    for (name, files, renames) in forms {
        let (outcome, problems) = check_form(cfg, &dir, &base, name, &files, renames);
        stats.add("forms", 1);
        stats.add("native runs", 1);
        stats.add(&format!("form {name}"), 1);
        for (signature, detail) in problems {
            found += 1;
            findings.add(
                cfg,
                Finding {
                    seed: index as u64,
                    form: name.into(),
                    signature,
                    detail: format!(
                        "{}\n{detail}\nbase: {}\nform: {}",
                        seed.name,
                        base.label(),
                        outcome.label()
                    ),
                    files: files.clone(),
                    base: base_files.clone(),
                    command: format!("{} check main.tal --engine native --json", talia_bin()),
                    extra: vec![seed.name.clone()],
                },
            );
        }
    }
    if found == 0 {
        let _ = std::fs::remove_dir_all(&dir);
    }
}
