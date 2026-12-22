use super::{graph::*, levels::LevelGraph, source::SourceGraph};
use serde_json::{Value, json};
use std::sync::OnceLock;

pub(super) fn cases() -> &'static [Value] {
    static CASES: OnceLock<Vec<Value>> = OnceLock::new();
    CASES.get_or_init(|| {
        serde_json::from_str(include_str!(
            "../../../tests/fixtures/tla-input/semantic/measured9.json"
        ))
        .unwrap()
    })
}

pub(super) fn packet6_cases() -> &'static [Value] {
    static CASES: OnceLock<Vec<Value>> = OnceLock::new();
    CASES.get_or_init(|| {
        serde_json::from_str(include_str!(
            "../../../tests/fixtures/tla-input/semantic/predicted6.json"
        ))
        .unwrap()
    })
}

pub(super) fn diagnostic(source: &SourceGraph, d: &SemanticDiagnostic) -> Value {
    let module = source
        .modules
        .iter()
        .find(|m| m.raw.file.as_str() == d.span.at.file.as_ref())
        .expect("diagnostic has a frozen source");
    let end = &module.raw.text[..d.span.bytes.end];
    json!({
        "severity": match d.severity { Severity::Error => "error", Severity::Warning => "warning" },
        "module": module.name,
        "place": [d.span.at.line, d.span.at.col,
            end.bytes().filter(|b| *b == b'\n').count() + 1,
            crate::tla_input::raw::parser_column(&module.raw.text, d.span.bytes.end) - 1],
        "message": d.message,
    })
}

#[track_caller]
pub(super) fn assert_case(
    case: &Value,
    source: &SourceGraph,
    scope: &ScopeGraph,
    levels: Option<&LevelGraph>,
) {
    let evidence = if let Some(measured) = case.get("measured_output").and_then(Value::as_str) {
        assert!(!measured.is_empty());
        format!("{}\nReference output:\n{measured}", case["evidence"])
    } else {
        case["evidence"].as_str().unwrap().to_owned()
    };
    assert!(
        source.diagnostics.is_empty(),
        "{}: {:?}",
        evidence,
        source.diagnostics
    );
    let mut actual: Vec<_> = scope
        .diagnostics
        .iter()
        .chain(levels.into_iter().flat_map(|l| &l.diagnostics))
        .map(|d| diagnostic(source, d).to_string())
        .collect();
    let expected_key = if case.get("gap").is_some() {
        "today"
    } else {
        "diagnostics"
    };
    let mut expected: Vec<_> = case[expected_key]
        .as_array()
        .unwrap()
        .iter()
        .map(Value::to_string)
        .collect();
    actual.sort();
    actual.dedup();
    expected.sort();
    expected.dedup();
    assert_eq!(
        actual.len(),
        expected.len(),
        "{}\nActual: {actual:#?}\nExpected: {expected:#?}",
        evidence
    );
    assert_eq!(actual, expected, "{}", evidence);
    if case.get("gap").is_some() {
        assert!(
            case["owner"].as_str().is_some_and(|s| !s.is_empty()),
            "{evidence}: gap needs an owner"
        );
        assert!(
            case["measured_output"]
                .as_str()
                .is_some_and(|s| !s.is_empty()),
            "{evidence}: gap needs the measured reference text"
        );
    }
    if let Some(gap) = case.get("coverage_gap").and_then(Value::as_str) {
        assert!(
            scope.gaps.iter().any(|g| g.reason.contains(gap))
                || levels.is_some_and(|l| l.gaps.iter().any(|g| g.reason.contains(gap))),
            "{}: missing retained gap {gap}; {:?}",
            evidence,
            scope.gaps
        );
    }
    if let Some(levels) = levels {
        assert!(
            levels.internal_faults.is_empty(),
            "{}: {:?}",
            evidence,
            levels.internal_faults
        );
    }
}

#[track_caller]
pub(super) fn inline(source: &SourceGraph, _scope: &ScopeGraph, _levels: Option<&LevelGraph>) {
    let root = source.module(
        source
            .root
            .expect("inline snapshot must have a source root"),
    );
    let path = std::path::Path::new(&root.raw.file);
    if !path
        .parent()
        .and_then(|p| p.file_name())
        .is_some_and(|n| n.to_string_lossy().starts_with("s23-p"))
    {
        let fixtures =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input");
        assert!(
            path.starts_with(&fixtures) && path.is_file(),
            "unrecognized inline snapshot folder: {}",
            path.display()
        );
        let measured = super::measured_roots::case_of(path).unwrap_or_else(|| {
            panic!(
                "{}: no measured root; s23_roots_full_sets compares the diagnostics of a fixture root",
                path.display()
            )
        });
        assert!(
            measured.get("unparsed").is_none(),
            "{}: s23_roots_full_sets does not compare an unparsed root",
            path.display()
        );
        return;
    }
    let (test, number) =
        super::test_modules::current().expect("inline snapshot must have a captured case number");
    let (_, suffix) = test
        .split_once("::semantic::")
        .expect("inline snapshot must belong to a named semantic test");
    let case = cases()
        .iter()
        .find(|c| c["test"] == suffix && c["case"] == number && c["module"] == root.name)
        .expect("every measured inline variant has an independent expectation");
    assert_eq!(
        case["sources"][format!("{}.tla", root.name)]
            .as_str()
            .unwrap(),
        root.raw.text,
        "{}: original bytes changed",
        case["evidence"]
    );
    for module in &source.modules {
        if let Some(text) = case["sources"]
            .get(format!("{}.tla", module.name))
            .and_then(Value::as_str)
        {
            assert_eq!(
                text, module.raw.text,
                "{}: sibling {} changed",
                case["evidence"], module.name
            );
        }
    }
    let complete = ScopeGraph::produce_instances(source);
    let levels = LevelGraph::produce_obligations(source, &complete);
    assert_case(case, source, &complete, Some(&levels));
}
