use crate::{
    artifact::Job,
    trace::{Actual, JobReport, STRUCTURAL_COVERAGE_INCOMPLETE},
};
use std::collections::BTreeMap;

pub(super) enum Coverage {
    Incomplete,
    Complete,
    Error(String),
}

impl Coverage {
    pub(super) fn for_jobs(jobs: &[Job], length: Option<usize>) -> Vec<Option<Self>> {
        if length.is_none() {
            return jobs.iter().map(|_| None).collect();
        }
        let mut groups = BTreeMap::<_, (bool, usize)>::new();
        for job in jobs {
            let (has_structural, count) = groups.entry((&job.scenario, &job.spec)).or_default();
            *has_structural |= job.kind == "structural";
            *count += 1;
        }
        jobs.iter()
            .map(|job| {
                let (has_structural, count) = groups[&(&job.scenario, &job.spec)];
                match job.kind.as_str() {
                    "refinement" if count > 1 => Some(Self::Incomplete),
                    "invariant" | "reach" | "assert" if has_structural => Some(Self::Incomplete),
                    _ => None,
                }
            })
            .collect()
    }
}

#[derive(Default)]
struct SafetyReads<'a> {
    error: Option<&'a str>,
    refinement_error: Option<&'a str>,
    unfinished: Vec<&'a str>,
}

pub(super) fn reflect(reports: &mut [JobReport], coverage: &[Option<Coverage>]) {
    let mut phase = crate::observe::span("symbolic_structural_coverage");
    let mut scenarios = BTreeMap::<_, SafetyReads>::new();
    let mut refinement_errors = 0;
    for (report, coverage) in reports.iter().zip(coverage) {
        let Some(Coverage::Incomplete | Coverage::Error(_)) = coverage else {
            continue;
        };
        let reads = scenarios
            .entry((report.scenario.clone(), report.spec.clone()))
            .or_default();
        match coverage {
            Some(Coverage::Error(error)) => {
                reads.error.get_or_insert(error);
                if report.kind == "refinement" {
                    reads.refinement_error.get_or_insert(error);
                    refinement_errors += 1;
                }
            }
            Some(Coverage::Incomplete) => reads.unfinished.push(&report.property),
            _ => {}
        }
    }
    let updates: Vec<_> = reports
        .iter()
        .enumerate()
        .filter_map(|(index, report)| {
            if !matches!(
                report.actual,
                Actual::BoundedHolds | Actual::BoundedUnreachable
            ) {
                return None;
            }
            let reads = scenarios.get(&(report.scenario.clone(), report.spec.clone()))?;
            if report.kind != "structural" {
                return reads
                    .refinement_error
                    .map(|error| (index, Some(error.to_owned()), None));
            }
            Some((
                index,
                reads.error.map(str::to_owned),
                (!reads.unfinished.is_empty()).then(|| {
                    format!(
                        "{STRUCTURAL_COVERAGE_INCOMPLETE}{}",
                        reads.unfinished.join(", ")
                    )
                }),
            ))
        })
        .collect();
    let mut refinement_errors_reflected = 0;
    for (index, error, reason) in updates {
        let report = &mut reports[index];
        refinement_errors_reflected += u64::from(report.kind != "structural");
        report.actual = if error.is_some() {
            Actual::ToolError
        } else {
            Actual::NotChecked
        };
        report.matched = report.actual.name() == report.expected;
        report.error = error;
        report.reason = reason;
    }
    if let Some(phase) = &mut phase {
        phase.count("refinement_errors", refinement_errors);
        phase.count("refinement_errors_reflected", refinement_errors_reflected);
    }
}
