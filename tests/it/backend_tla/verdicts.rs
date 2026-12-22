use crate::support;
use talia::{backend, backend::core, check};

fn checked(name: &str) -> check::Checked {
    let source = std::fs::read_to_string(format!("tests/fixtures/correctness/{name}.tal")).unwrap();
    let provider = talia::modules::FileMapProvider::new(std::collections::BTreeMap::from([(
        format!("{name}.tal"),
        source,
    )]))
    .unwrap();
    let project = talia::modules::load(&provider, &format!("{name}.tal")).unwrap();
    check::check_with_names(project.declarations, project.names).unwrap()
}

fn compile(name: &str, apalache: bool) -> backend::Compilation {
    let checked = checked(name);
    if apalache {
        backend::compile_apalache(&checked, "Model", Some(2)).unwrap()
    } else {
        backend::compile(&checked, "Model").unwrap()
    }
}

#[test]
fn reachable_expressions_include_each_entry_guard_and_its_children() {
    let compilation = compile("c1", false);
    let model = &compilation.source;
    let reachable = model.reachable_expressions();
    let guards = model
        .actions
        .iter()
        .flat_map(|action| match &action.kind {
            core::ActionKind::Updates(updates) => updates
                .writes
                .iter()
                .flat_map(|write| match write {
                    core::Write::Entries { entries, .. } => entries
                        .iter()
                        .filter_map(|entry| entry.guard)
                        .collect::<Vec<_>>(),
                    _ => Vec::new(),
                })
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect::<Vec<_>>();
    assert!(!guards.is_empty());
    for guard in guards {
        assert!(reachable.contains(&guard), "missing guard {guard:?}");
    }
}

#[test]
fn record_update_source_adds_an_apalache_runtime_check() {
    let compilation = compile("c2", true);
    assert!(
        compilation
            .artifacts
            .source
            .contains("division requires a positive divisor")
    );
    assert!(!compilation.target.runtime_checks.is_empty());
}

#[test]
fn ordinary_requires_calls_emit_a_located_tla_runtime_check() {
    for apalache in [false, true] {
        let compilation = compile("requires", apalache);
        assert!(
            compilation
                .artifacts
                .source
                .contains("call to 'positive' violates requires")
        );
        assert!(compilation.artifacts.source.contains("requires.tal:5:12"));
    }
}

#[test]
fn callback_requires_errors_have_one_place_on_native_and_tla() {
    for (name, expected) in [
        (
            "requires-accumulator",
            "requires-accumulator.tal:6:29: call to 'combine' violates requires",
        ),
        (
            "requires-callback",
            "requires-callback.tal:6:24: call to 'positive' violates requires",
        ),
    ] {
        let checked = checked(name);
        let compilation = backend::compile(&checked, "Model").unwrap();
        assert!(compilation.artifacts.source.contains(expected), "{name}");
        let report =
            talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(!report.jobs.is_empty(), "{name}");
        for job in &report.jobs {
            assert_eq!(
                job.actual,
                talia::trace::Actual::ToolError,
                "{name}: {job:#?}"
            );
            let error = job.error.as_deref().unwrap_or_default();
            assert!(error.contains(expected), "{name}: {error}");
        }
    }
}

mod callbacks;
mod tool_apalache;
