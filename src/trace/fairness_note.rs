use super::*;

pub(super) fn undecided_inexact_fairness(report: &mut Report, checked: &Checked) -> bool {
    let mut passed = true;
    for job in &mut report.jobs {
        if job.kind != "refinement_fairness" || job.actual != Actual::Counterexample {
            continue;
        }
        let reason = checked
            .declarations
            .iter()
            .filter(|declaration| declaration.name == job.spec)
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Spec { refinements, .. } => refinements
                    .iter()
                    .find(|refinement| {
                        format!("{}.fairness", refinement.target.name) == job.property
                    })
                    .and_then(|refinement| refinement.fairness_note.clone()),
                _ => None,
            });
        if let Some(reason) = reason {
            job.actual = Actual::NotChecked;
            job.matched = false;
            job.error = Some(reason);
            passed = false;
        }
    }
    passed
}
