use super::*;
use crate::{backend, bound, budget::Budget, explore, plan};
use std::sync::Arc;

pub fn bound_json(sources_json: &str, scenario: Option<String>) -> String {
    crate::stack::grow(|| {
        render(|| {
            let checked = load(sources_json)?;
            let selected = select(&checked, scenario.as_deref())?;
            let model = backend::resolve::resolve(&checked)
                .map_err(|e| diagnostic("compile", e.message, Some(e.span)))?;
            Ok(serde_json::to_string(&bound::compute(
                &model,
                &checked,
                &selected.selected,
                scenario.filter(|s| !s.is_empty()),
            ))
            .unwrap())
        })
    })
}

pub fn check_json(
    sources_json: &str,
    scenario: Option<String>,
    max_states: u32,
    max_millis: u32,
    graph: u32,
    unverified_view: u32,
    repeatable_numbering: u32,
) -> String {
    let budget = Budget::new(Some(max_states as u64), Some(max_millis as u64));
    crate::stack::grow(|| {
        render(|| {
            let budget = Arc::new(budget.map_err(|e| diagnostic("input", e, None))?);
            if graph > 1 {
                return Err(diagnostic("input", "graph must be 0 or 1", None));
            }
            if unverified_view > 1 {
                return Err(diagnostic("input", "unverified_view must be 0 or 1", None));
            }
            let checked = load(sources_json)?;
            let selected = select(&checked, scenario.as_deref())?;
            let compilation = backend::compile(&checked, "Model")
                .map_err(|e| diagnostic("compile", e.message, Some(e.span)))?;
            let static_bound = bound::compute(
                &compilation.source,
                &checked,
                &selected.selected,
                scenario.filter(|s| !s.is_empty()),
            );
            let mut report = explore::check_with_options(
                &compilation.source,
                &checked,
                &selected.selected,
                &explore::Options {
                    budget: Some(budget),
                    graph: graph == 1,
                    workers: 1,
                    repeatable_numbering: repeatable_numbering == 1,
                    timeout: Some(std::time::Duration::from_secs(60)),
                    ..Default::default()
                },
                true,
            );
            report.bound = Some(static_bound);
            crate::trace::apply_view_gate(&mut report, &checked, unverified_view == 1, false);
            report.include_selection(selected.summary, &selected.unselected, &["native"]);
            let sources: Vec<Source> = serde_json::from_str(sources_json)
                .map_err(|e| diagnostic("input", e.to_string(), None))?;
            let record = crate::source_record::record(
                sources
                    .iter()
                    .map(|source| (source.name.as_str(), source.text.as_str())),
                true,
            );
            Ok(crate::source_record::with_sources(report.json(), &record))
        })
    })
}
fn select(
    checked: &check::Checked,
    scenario: Option<&str>,
) -> Result<plan::SelectedJobs, Diagnostic<'static>> {
    let jobs = plan::jobs(checked).map_err(|e| diagnostic("plan", e.message, Some(e.span)))?;
    plan::select_owned_jobs(
        checked,
        jobs,
        &plan::SelectionRequest {
            scenario: scenario
                .filter(|s| !s.is_empty())
                .map(|s| vec![s.to_owned()])
                .unwrap_or_default(),
            property: vec![],
        },
    )
    .map_err(|e| diagnostic("plan", e, None))
}
fn load(sources_json: &str) -> Result<check::Checked, Diagnostic<'static>> {
    let sources: Vec<Source> =
        serde_json::from_str(sources_json).map_err(|e| diagnostic("input", e.to_string(), None))?;
    if sources.is_empty() {
        return Err(diagnostic("input", "at least one source is required", None));
    }
    let mut declarations = vec![];
    for source in sources {
        declarations.extend(
            parser::parse(&source.name, &source.text)
                .map_err(|e| diagnostic("parse", e.message, Some(e.span)))?,
        );
    }
    check::check(declarations).map_err(|e| diagnostic("check", e.message, Some(e.span)))
}
fn render(f: impl FnOnce() -> Result<String, Diagnostic<'static>>) -> String {
    match f() {
        Ok(text) => text,
        Err(diagnostic) => serde_json::to_string(&Diagnostics {
            format: "talia-check-v1",
            jobs: [],
            warnings: [],
            diagnostics: [diagnostic],
        })
        .unwrap(),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_playground_accepts_an_unverified_view_only_on_request_and_keeps_the_mark() {
        let text =
            include_str!("../../tests/fixtures/view-safety/safe-unknown/tautology_guard.tal");
        let sources = serde_json::json!([{"name": "m.tal", "text": text}]).to_string();
        let run = |accept: u32| -> serde_json::Value {
            let json = super::check_json(&sources, None, 1_000_000, 60_000, 0, accept, 0);
            serde_json::from_str(&json).unwrap()
        };
        for (accept, accepted) in [(0, false), (1, true)] {
            let report = run(accept);
            let conditional: Vec<&serde_json::Value> = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["view"]["conditional"].is_string())
                .collect();
            assert!(!conditional.is_empty(), "{report}");
            for job in conditional {
                assert_eq!(job["view"]["accepted"], accepted, "{job}");
                assert!(
                    job["view"]["conditional"]
                        .as_str()
                        .unwrap()
                        .contains("unverified view")
                );
                if !accepted {
                    assert_eq!(job["matched"], false, "{job}");
                }
            }
            assert_eq!(report["sources"][0]["text"], text);
        }
        let refused = run(2);
        let message = refused["diagnostics"][0]["message"].as_str().unwrap();
        assert!(message.contains("unverified_view"), "{message}");
    }
}
