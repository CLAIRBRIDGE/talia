use super::*;
use crate::tla_input::{Refusal, ast::Unit, files};
use std::path::{Path, PathBuf};

fn fixture(name: &str) -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/tla-input")
            .join(format!("{name}.tla")),
    )
    .unwrap()
}

fn raw(name: &str, text: &str) -> RawSource {
    RawSource::parse(&format!("{name}.tla"), text).unwrap()
}

fn definition<'a>(module: &'a RawModule, name: &str) -> &'a RawDefinition {
    module
        .units
        .iter()
        .find_map(|u| match &u.kind {
            RawUnitKind::Definition(d) if d.name.text == name => Some(d),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing definition {name}"))
}

fn order(module: &RawModule) -> Vec<String> {
    module
        .units
        .iter()
        .map(|u| match &u.kind {
            RawUnitKind::Declaration { variable, names } => format!(
                "{}:{}",
                if *variable { "var" } else { "const" },
                names
                    .iter()
                    .map(|n| n.name.text.as_str())
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            RawUnitKind::Definition(d) => d.name.text.clone(),
            RawUnitKind::Instance(_) => "INSTANCE".into(),
            RawUnitKind::Recursive(_) => "RECURSIVE".into(),
            RawUnitKind::Theorem(s) | RawUnitKind::Assumption(s) => format!(
                "{}:{}",
                s.keyword.text,
                s.name.as_ref().map_or("", |n| n.text.as_str())
            ),
            RawUnitKind::OpaqueProof => "proof".into(),
            RawUnitKind::InnerModule(m) => format!("module:{}", m.name.text),
            RawUnitKind::UseHide { hide } => if *hide { "HIDE" } else { "USE" }.into(),
            RawUnitKind::Unparsed => "unparsed".into(),
        })
        .collect()
}

fn same(actual: PResult<Module>, expected: PResult<Module>, file: &str) {
    match (actual, expected) {
        (Ok(a), Ok(b)) => assert_eq!(format!("{a:#?}"), format!("{b:#?}"), "{file}"),
        (Err(a), Err(b)) => {
            assert_eq!(a.kind, b.kind, "{file}");
            assert_eq!(a.place, b.place, "{file}");
            assert_eq!(a.message, b.message, "{file}");
        }
        (a, b) => panic!("{file}: projection {a:?}, existing parser {b:?}"),
    }
}

fn existing(file: &str, text: &str) -> Result<Module, Refusal> {
    Parser::new(file, lex(file, text)?).module()
}

fn compatible(source: &RawSource) {
    let expected = lex(&source.file, &source.text).unwrap();
    assert_eq!(source.tokens.len(), expected.len());
    for (raw, old) in source.tokens.iter().zip(expected) {
        assert_eq!(raw.token.tok, old.tok);
        assert_eq!((raw.token.line, raw.token.col), (old.line, old.col));
    }
    same(
        source.project(),
        existing(&source.file, &source.text),
        &source.file,
    );
}

fn spans(source: &RawSource, module: &RawModule) {
    let mut end = module.header.bytes.end;
    for unit in &module.units {
        assert!(end <= unit.span.bytes.start, "overlapping units: {unit:?}");
        assert!(unit.span.bytes.end <= module.span.bytes.end);
        assert!(!source.slice(&unit.span).is_empty());
        let start = unit.span.bytes.start;
        let prefix = &source.text[..start];
        assert_eq!(
            unit.span.at.line,
            prefix.bytes().filter(|b| *b == b'\n').count() + 1
        );
        assert_eq!(
            unit.span.at.col,
            prefix.rsplit('\n').next().unwrap().chars().count() + 1
        );
        if let RawUnitKind::InnerModule(inner) = &unit.kind {
            spans(source, inner);
        }
        end = unit.span.bytes.end;
    }
}

#[test]
fn tlaps_statements_and_proofs() {
    let text = "---- MODULE TLAPS ----\n\
        CONSTANT P(_)\n\
        THEOREM Named == TRUE\n\
        PROOF\n  <1>1. DEFINE Hidden == Missing\n  <1> QED BY <1>1\n\
        THEOREM Scoped == ASSUME NEW c PROVE c = c\n\
        BY Missing\n\
        THEOREM TRUE OBVIOUS\n\
        ASSUME Kept == TRUE\n\
        USE Kept\nHIDE Kept\nAfter == TRUE\n====\n";
    let source = raw("TLAPS", text);
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        [
            "const:P",
            "THEOREM:Named",
            "proof",
            "THEOREM:Scoped",
            "proof",
            "THEOREM:",
            "proof",
            "ASSUME:Kept",
            "USE",
            "HIDE",
            "After"
        ]
    );
    let RawUnitKind::Theorem(named) = &module.units[1].kind else {
        panic!()
    };
    assert_eq!(source.slice(&named.header), "THEOREM Named ==");
    assert_eq!(source.slice(&named.body.span), "TRUE");
    assert!(named.body.parsed.is_some());
    assert!(!named.opaque);
    assert_eq!(
        source.slice(&module.units[2].span),
        "PROOF\n  <1>1. DEFINE Hidden == Missing\n  <1> QED BY <1>1"
    );
    let RawUnitKind::Theorem(scoped) = &module.units[3].kind else {
        panic!()
    };
    assert!(scoped.opaque);
    assert!(scoped.body.parsed.is_none());
    assert_eq!(source.slice(&scoped.body.span), "ASSUME NEW c PROVE c = c");
    assert_eq!(source.slice(&module.units[4].span), "BY Missing");
    assert_eq!(source.slice(&module.units[6].span), "OBVIOUS");
    spans(&source, module);
    compatible(&source);
}

#[test]
fn modnest_blocks() {
    let source = raw("ModNest", &fixture("ModNest"));
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        ["var:x", "module:Inner", "Init", "Next", "Inv", "I"]
    );
    let RawUnitKind::InnerModule(inner) = &module.units[1].kind else {
        panic!()
    };
    assert_eq!(order(inner), ["var:y", "Two"]);
    assert_eq!(inner.span.at.line, 5);
    assert_eq!(source.slice(&definition(inner, "Two").body.span), "y + 2");
    let instance = definition(module, "I");
    assert_eq!(instance.params.len(), 1);
    assert_eq!(instance.params[0].name.text, "y");
    assert_eq!(instance.params[0].arity, 0);
    assert_eq!(source.slice(&instance.body.span), "INSTANCE Inner");
    let projected = source.project().unwrap();
    assert!(matches!(&projected.units[1], Unit::Skipped));
    spans(&source, module);
    compatible(&source);
}

#[test]
fn subexpr_statements_and_selectors() {
    let source = raw("SubExpr", &fixture("SubExpr"));
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        [
            "var:x",
            "Init",
            "Next",
            "Inv",
            "Inv1",
            "Inv2",
            "Inv3",
            "THEOREM:Bounded",
            "ASSUME:",
            "ASSUME:Two",
            "ASSUME:"
        ]
    );
    for index in 1..=3 {
        let def = definition(module, &format!("Inv{index}"));
        let selector = &def.body.selectors[0];
        assert_eq!(selector.base.text, "Inv");
        assert_eq!(selector.steps[0].spelling, index.to_string());
        assert_eq!(source.slice(&selector.span), format!("Inv!{index}"));
    }
    let RawUnitKind::Theorem(statement) = &module.units[7].kind else {
        panic!()
    };
    assert_eq!(statement.name.as_ref().unwrap().text, "Bounded");
    assert!(statement.body.parsed.is_some());
    let RawUnitKind::Assumption(statement) = &module.units[8].kind else {
        panic!()
    };
    assert_eq!(statement.body.selectors[0].steps[0].spelling, ":");
    let projected = source.project().unwrap();
    for name in ["Inv!1", "Inv!2", "Inv!3", "Bounded", "Bounded!:", "Two!:"] {
        assert!(
            projected
                .units
                .iter()
                .any(|u| matches!(u, Unit::Def(d) if d.name == name))
        );
    }
    spans(&source, module);
    compatible(&source);
}

#[test]
fn cenlabel_and_parameter_mirror() {
    let source = raw("CenLabel", &fixture("CenLabel"));
    let inv = definition(&source.modules[0], "Inv");
    let label = &inv.body.labels[0];
    assert_eq!(label.name.text, "P0");
    assert!(label.params.is_empty());
    assert_eq!(source.slice(&label.header), "P0::");
    assert_eq!(source.slice(&label.body), "x >= 0");
    assert_eq!((label.name.span.at.line, label.name.span.at.col), (7, 8));
    compatible(&source);
    let mirror = raw(
        "Labels",
        "---- MODULE Labels ----\nInv == \\A i \\in {0} : P(i):: i = 0\n====",
    );
    let label = &definition(&mirror.modules[0], "Inv").body.labels[0];
    assert_eq!(
        label
            .params
            .iter()
            .map(|p| p.text.as_str())
            .collect::<Vec<_>>(),
        ["i"]
    );
    assert_eq!(mirror.slice(&label.header), "P(i)::");
    assert_eq!(mirror.slice(&label.body), "i = 0");
    assert!(mirror.project().is_err());
    compatible(&mirror);
}

#[test]
fn latermods_blocks() {
    let source = raw("LaterMods", &fixture("LaterMods"));
    assert_eq!(
        source
            .modules
            .iter()
            .map(|m| m.name.text.as_str())
            .collect::<Vec<_>>(),
        ["LaterMods", "LaterModsLimit", "LaterModsCounter"]
    );
    assert_eq!(
        order(&source.modules[0]),
        ["var:n", "H", "Init", "Next", "Inv"]
    );
    assert_eq!(order(&source.modules[1]), ["Limit"]);
    assert_eq!(order(&source.modules[2]), ["var:c", "Inc"]);
    assert_eq!(
        source.modules[0]
            .extends
            .iter()
            .map(|n| n.text.as_str())
            .collect::<Vec<_>>(),
        ["Naturals", "LaterModsLimit"]
    );
    let mut end = 0;
    for module in &source.modules {
        assert!(end <= module.span.bytes.start);
        let selected = files::module_text(&source.text, Some(&module.name.text)).unwrap();
        same(
            source.project_module(module),
            existing(&source.file, &selected),
            &source.file,
        );
        spans(&source, module);
        end = module.span.bytes.end;
    }
    compatible(&source);
}

#[test]
fn integers_prefix_and_arities() {
    let text = "---- MODULE Integers ----\nEXTENDS Naturals\n\
        CONSTANT C, Op(_, _), _ + _\n\
        RECURSIVE F(_), G(_, _)\n\
        F(n) == n\nG(n, m) == n\n\
        Higher(Apply(_), x) == Apply(x)\n\
        LOCAL -. a == 0 - a\n====\n";
    let source = raw("Integers", text);
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        ["const:C,Op,+", "RECURSIVE", "F", "G", "Higher", "-."]
    );
    let RawUnitKind::Declaration { names, .. } = &module.units[0].kind else {
        panic!()
    };
    assert_eq!(names.iter().map(|n| n.arity).collect::<Vec<_>>(), [0, 2, 2]);
    assert_eq!(source.slice(&names[1].span), "Op(_, _)");
    let RawUnitKind::Recursive(names) = &module.units[1].kind else {
        panic!()
    };
    assert_eq!(names.iter().map(|n| n.arity).collect::<Vec<_>>(), [1, 2]);
    let higher = definition(module, "Higher");
    assert_eq!(
        higher.params.iter().map(|p| p.arity).collect::<Vec<_>>(),
        [1, 0]
    );
    let prefix = definition(module, "-.");
    assert_eq!(prefix.form, DefinitionForm::Prefix);
    assert_eq!(prefix.params.len(), 1);
    assert_eq!(prefix.params[0].name.text, "a");
    assert!(module.units[5].local);
    assert_eq!(source.slice(&prefix.header), "LOCAL -. a ==");
    assert_eq!(source.slice(&prefix.body.span), "0 - a");
    let error = source.project().unwrap_err();
    assert_eq!(error.message, "a user prefix operator (census OP11)");
    compatible(&source);
    let refused = raw("RefusePrefixOp", &fixture("RefusePrefixOp"));
    assert_eq!(definition(&refused.modules[0], "-.").params.len(), 1);
    compatible(&refused);
    spans(&source, module);
}

fn tla_files(folder: &Path, result: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            tla_files(&path, result);
        } else if path.extension().is_some_and(|e| e == "tla") {
            result.push(path);
        }
    }
}

#[test]
fn every_fixture_projection() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input");
    let mut paths = Vec::new();
    tla_files(&folder, &mut paths);
    paths.sort();
    assert!(!paths.is_empty());
    for path in paths {
        let file = path.to_str().unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        match RawSource::parse(file, &text) {
            Ok(source) => {
                compatible(&source);
                for module in &source.modules {
                    spans(&source, module);
                }
            }
            Err(error) => same(Err(error), existing(file, &text), file),
        }
        if let Some(selected) = files::module_text(&text, None) {
            same(
                RawSource::parse(file, &selected).and_then(|s| s.project()),
                existing(file, &selected),
                file,
            );
        }
    }
}

#[path = "boundaries.rs"]
mod boundaries;
