use super::source::SourceGraph;
use serde_json::Value;
use std::{collections::BTreeMap, path::Path, sync::OnceLock};

pub(super) fn fixtures() -> &'static Path {
    static DIR: OnceLock<std::path::PathBuf> = OnceLock::new();
    DIR.get_or_init(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input"))
}

pub(super) fn cases() -> &'static BTreeMap<String, Value> {
    static CASES: OnceLock<BTreeMap<String, Value>> = OnceLock::new();
    CASES.get_or_init(|| {
        let mut cases = BTreeMap::new();
        for file in ["measured-roots.json", "measured-folders.json"] {
            let text = std::fs::read_to_string(fixtures().join("semantic").join(file)).unwrap();
            let list: Vec<Value> = serde_json::from_str(&text).unwrap();
            for case in list {
                let root = case["root"].as_str().unwrap().to_string();
                assert!(cases.insert(root.clone(), case).is_none(), "{root} twice");
            }
        }
        cases
    })
}

pub(super) fn case_of(path: &Path) -> Option<&'static Value> {
    let relative = path.strip_prefix(fixtures()).ok()?;
    cases().get(relative.to_str()?)
}

pub(super) fn unmeasured(path: &Path, found: &[Value]) -> Option<String> {
    let Some(case) = case_of(path) else {
        return Some(format!(
            "{}: no TLC measurement of this fixture module",
            path.display()
        ));
    };
    if found.is_empty() || case.get("unparsed").is_some() {
        return None;
    }
    let measured = case["diagnostics"].as_array().unwrap();
    let extra: Vec<_> = found.iter().filter(|d| !measured.contains(d)).collect();
    (!extra.is_empty()).then(|| format!("{}: not in TLC's set: {extra:?}", path.display()))
}

pub(super) fn needs_absent_library(source: &SourceGraph) -> bool {
    crate::tla_input::sources::library_folder().is_none()
        && source
            .edges
            .iter()
            .any(|e| e.resolution == super::source::EdgeResolution::Missing)
}

pub(super) const PARSE_ERRORS_NOT_REPRODUCED: &[(&str, &str)] = &[
    (
        "CastSelectLambda.tla",
        "a LAMBDA in parentheses (SANY: parse error); refused by the cast rule before it",
    ),
    (
        "CastSelectLambdaUnknown.tla",
        "a LAMBDA in parentheses (SANY: parse error); refused by the cast rule before it",
    ),
    (
        "Round8G5Expanded.tla",
        "a LAMBDA in parentheses (SANY: parse error); refused by the cast rule before it",
    ),
    (
        "RefusePrefixOp.tla",
        "a user definition of the prefix operator -. (SANY: parse error); refused as census OP11",
    ),
];

pub(super) fn unparsed_fault(
    root: &str,
    case: &Value,
    syntax: bool,
    message: Option<&str>,
) -> Option<String> {
    let text = case.get("unparsed")?.as_str().unwrap();
    if text.contains("***Parse Error***") || text.contains("Lexical error") {
        if PARSE_ERRORS_NOT_REPRODUCED.iter().any(|(r, _)| *r == root) {
            return None;
        }
        return (!syntax).then(|| {
            format!("{root}: SANY gives a parse error; the importer gives {message:?} (syntax: {syntax})")
        });
    }
    let message = message?;
    let ours = message.split("\n(talia: ").next().unwrap();
    let held = ours
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .all(|l| text.contains(l));
    (!held).then(|| format!("{root}: SANY aborts with {text:?}; the importer gives {message:?}"))
}
