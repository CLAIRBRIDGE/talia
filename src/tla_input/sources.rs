use super::{Place, Refusal};
use std::{fs, path::Path, path::PathBuf};

pub const SHIPPED_PREFIX: &str = "<talia>/";

/// Unchanged copies of TLA+ CommunityModules (MIT) and of the standard module
/// Bags of the TLA+ tools (MIT); origin and license in `libraries/tla/README.md`.
const SHIPPED: &[(&str, &str)] = &[
    (
        "BagsExt",
        include_str!("../../libraries/tla/community/BagsExt.tla"),
    ),
    (
        "Bitwise",
        include_str!("../../libraries/tla/community/Bitwise.tla"),
    ),
    (
        "DyadicRationals",
        include_str!("../../libraries/tla/community/DyadicRationals.tla"),
    ),
    (
        "FiniteSetsExt",
        include_str!("../../libraries/tla/community/FiniteSetsExt.tla"),
    ),
    (
        "FiniteSetsExtTheorems",
        include_str!("../../libraries/tla/community/FiniteSetsExtTheorems.tla"),
    ),
    (
        "Folds",
        include_str!("../../libraries/tla/community/Folds.tla"),
    ),
    (
        "FoldsTheorems",
        include_str!("../../libraries/tla/community/FoldsTheorems.tla"),
    ),
    (
        "FunctionTheorems",
        include_str!("../../libraries/tla/community/FunctionTheorems.tla"),
    ),
    (
        "Functions",
        include_str!("../../libraries/tla/community/Functions.tla"),
    ),
    (
        "GraphTheorems",
        include_str!("../../libraries/tla/community/GraphTheorems.tla"),
    ),
    (
        "Graphs",
        include_str!("../../libraries/tla/community/Graphs.tla"),
    ),
    (
        "Relation",
        include_str!("../../libraries/tla/community/Relation.tla"),
    ),
    (
        "SequencesExt",
        include_str!("../../libraries/tla/community/SequencesExt.tla"),
    ),
    (
        "SequencesExtTheorems",
        include_str!("../../libraries/tla/community/SequencesExtTheorems.tla"),
    ),
    (
        "UndirectedGraphs",
        include_str!("../../libraries/tla/community/UndirectedGraphs.tla"),
    ),
    (
        "VectorClocks",
        include_str!("../../libraries/tla/community/VectorClocks.tla"),
    ),
    (
        "Bags",
        include_str!("../../libraries/tla/standard/Bags.tla"),
    ),
    ("SVG", include_str!("../../libraries/tla/community/SVG.tla")),
    (
        "Randomization",
        include_str!("../../libraries/tla/standard/Randomization.tla"),
    ),
    (
        "IOUtils",
        include_str!("../../libraries/tla/community/IOUtils.tla"),
    ),
    (
        "Json",
        include_str!("../../libraries/tla/community/Json.tla"),
    ),
    ("CSV", include_str!("../../libraries/tla/community/CSV.tla")),
];

pub const JAVA_ONLY: &[&str] = &["TLCExt"];

pub const TABLE_MODULES: &[&str] = &[
    "Naturals",
    "Integers",
    "Sequences",
    "FiniteSets",
    "TLC",
    "TLAPS",
];

pub const NOT_FOUND_HINT: &str =
    "a module that is neither in this folder, nor in TALIA_TLA_LIBRARY, nor shipped with talia";

pub fn shipped(name: &str) -> Option<&'static str> {
    SHIPPED
        .iter()
        .find(|(module, _)| *module == name)
        .map(|(_, text)| *text)
}

pub fn shipped_names() -> impl Iterator<Item = &'static str> {
    SHIPPED.iter().map(|(name, _)| *name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Folder,
    Embedded,
    Library,
    Shipped,
}

pub struct Source {
    pub file: String,
    pub text: String,
    pub origin: Origin,
    pub select: Option<String>,
}

pub fn library_folder() -> Option<PathBuf> {
    std::env::var_os("TALIA_TLA_LIBRARY")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

fn read(path: &Path, origin: Origin, select: Option<String>) -> Result<Source, Refusal> {
    let file = path.display().to_string();
    let text = fs::read_to_string(path).map_err(|error| {
        Refusal::syntax(
            Place::new(&file, 1, 1),
            &format!("cannot read the module: {error}"),
        )
    })?;
    Ok(Source {
        file,
        text,
        origin,
        select,
    })
}

pub fn root(path: &Path) -> Result<Source, Refusal> {
    read(path, Origin::Folder, None)
}

pub fn find(folder: &Path, name: &str, how: &str, place: &Place) -> Result<Source, Refusal> {
    let file = format!("{name}.tla");
    let local = folder.join(&file);
    if local.is_file() {
        return read(&local, Origin::Folder, embedded(&local, name));
    }
    let importing = Path::new(&*place.file);
    if let Ok(text) = fs::read_to_string(importing)
        && super::files::holds_nested(&text, name)
    {
        return Err(Refusal::unsupported(
            place.clone(),
            &format!("{how} {name}: a module inside a module"),
        ));
    }
    if let Ok(text) = fs::read_to_string(importing)
        && super::files::holds_module(&text, name)
    {
        return read(importing, Origin::Embedded, Some(name.to_string()));
    }
    if super::java_out::MODULES.contains(&name)
        && let Some(text) = shipped(name)
    {
        return Ok(Source {
            file: format!("{SHIPPED_PREFIX}{file}"),
            text: text.to_string(),
            origin: Origin::Shipped,
            select: None,
        });
    }
    if JAVA_ONLY.contains(&name) {
        return Err(Refusal::unsupported(
            place.clone(),
            &format!("{how} {name}: the module exists only as Java code in TLC (census V3)"),
        ));
    }
    if let Some(path) = library_folder()
        .map(|library| library.join(&file))
        .filter(|path| path.is_file())
    {
        return read(&path, Origin::Library, embedded(&path, name));
    }
    if let Some(text) = shipped(name) {
        return Ok(Source {
            file: format!("{SHIPPED_PREFIX}{file}"),
            text: text.to_string(),
            origin: Origin::Shipped,
            select: None,
        });
    }
    Err(Refusal::unsupported(
        place.clone(),
        &format!("{how} {name}: {NOT_FOUND_HINT}"),
    ))
}

fn embedded(path: &Path, name: &str) -> Option<String> {
    (path.file_stem().is_none_or(|stem| stem != name)).then(|| name.to_string())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Same {
    Bytes,
    Tree,
    Changed,
}

#[derive(Clone, Debug)]
pub struct Read {
    pub file: String,
    pub origin: Origin,
    pub same: Same,
}

pub fn record(source: &Source, module: &super::ast::Module, text: &str) -> Read {
    let same = match (source.origin, shipped(&module.name)) {
        (Origin::Shipped, _) => Same::Bytes,
        (_, Some(own)) if own == source.text || own == text => Same::Bytes,
        (_, Some(own)) => {
            let parsed = super::lexer::lex(&source.file, own)
                .ok()
                .and_then(|tokens| {
                    super::parser::Parser::new(&source.file, tokens)
                        .module()
                        .ok()
                });
            match parsed {
                Some(parsed) if shape(&parsed) == shape(module) => Same::Tree,
                _ => Same::Changed,
            }
        }
        (_, None) => Same::Changed,
    };
    Read {
        file: source.file.clone(),
        origin: source.origin,
        same,
    }
}

fn shape(module: &super::ast::Module) -> String {
    let names: Vec<&String> = module.extends.iter().map(|(name, _)| name).collect();
    let raw = format!("{} {names:?} {:?}", module.name, module.units);
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw.as_str();
    while let Some(start) = rest.find("Place { file: ") {
        out.push_str(&rest[..start]);
        let after = &rest[start..];
        match after.find(" }") {
            Some(end) => rest = &after[end + 2..],
            None => {
                rest = after;
                break;
            }
        }
    }
    out.push_str(rest);
    out
}
