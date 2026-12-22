use super::*;
use crate::trace::{Actual, Report, Warning, WarningKind};

fn repeatable(options: &Options) -> bool {
    options.deterministic || options.tlc_parity || options.repeatable_numbering
}

fn clock_stop(report: &Report) -> Option<&'static str> {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    if crate::trace::interrupted_by_signal() {
        return Some("an interrupt (Ctrl-C or SIGTERM)");
    }
    if report.jobs.iter().any(|job| {
        job.incomplete
            .as_ref()
            .is_some_and(|stop| stop.budget == "max_millis")
    }) {
        return Some("a time limit (--max-millis)");
    }
    if report
        .jobs
        .iter()
        .any(|job| job.engine == "native" && job.actual == Actual::Timeout)
    {
        return Some("--timeout");
    }
    None
}

pub(super) fn apply(options: &Options, report: &mut Report) {
    if !repeatable(options) {
        return;
    }
    if options
        .budget
        .as_ref()
        .is_some_and(|budget| budget.max_millis().is_some())
        && !report.jobs.is_empty()
        && !report
            .warnings
            .iter()
            .any(|warning| warning.kind == WarningKind::ClockNotRepeatable)
    {
        report.warnings.insert(
            0,
            Warning {
                kind: WarningKind::ClockNotRepeatable,
                message: "a time limit (--max-millis) can stop this run, and the output of a stopped run is not repeatable"
                    .into(),
                source: crate::ast::Span {
                    file: String::new(),
                    line: 0,
                    column: 0,
                    start: 0,
                    end: 0,
                    node: None,
                },
                value: None,
                places: Vec::new(),
                trace: None,
            },
        );
    }
    if let Some(cause) = clock_stop(report) {
        report.clauses.push(format!(
            "stopped by time ({cause}): this output is not repeatable; the same command gives the same output only when the clock does not stop the run"
        ));
    }
}
