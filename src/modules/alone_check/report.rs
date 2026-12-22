use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cause {
    NotRun,
    Outside,
    Guard,
    Inside,
    Compare,
    Write,
    Apply,
}

pub(super) struct Finding {
    pub(super) cell: usize,
    pub(super) cause: Cause,
    pub(super) item: String,
    pub(super) reason: String,
    pub(super) span: Span,
}

fn place(span: &Span) -> String {
    format!("{}:{}", alone_step::module_name(&span.file), span.line)
}

fn unique(values: impl Iterator<Item = String>) -> Vec<String> {
    let mut seen = Vec::new();
    for value in values {
        if !value.is_empty() && !seen.contains(&value) {
            seen.push(value);
        }
    }
    seen
}

impl Checker<'_> {
    pub(super) fn warnings(&self) -> Vec<(CheckWarning, Vec<Span>)> {
        let mut groups: Vec<((usize, Cause), Vec<&Finding>)> = Vec::new();
        for finding in &self.findings {
            let key = (finding.cell, finding.cause);
            match groups.iter_mut().find(|(group, _)| *group == key) {
                Some((_, list)) => list.push(finding),
                None => groups.push((key, vec![finding])),
            }
        }
        groups
            .into_iter()
            .map(|((cell, cause), list)| {
                let mut places: Vec<Span> = Vec::new();
                for finding in &list {
                    if !places.contains(&finding.span) {
                        places.push(finding.span.clone());
                    }
                }
                let warning = CheckWarning {
                    kind: CheckWarningKind::NotCellStep,
                    message: self.message(cell, cause, &list),
                    help: String::new(),
                    span: list[0].span.clone(),
                };
                (warning, places)
            })
            .collect()
    }

    fn message(&self, cell: usize, cause: Cause, list: &[&Finding]) -> String {
        let (key, step) = (self.cells[cell].key, self.cells[cell].step);
        let module = &step.module;
        let alone = if step.arguments.is_empty() {
            format!("{module} alone")
        } else {
            format!("{module} alone with {}", step.arguments.join(", "))
        };
        let mut first: Vec<&Finding> = Vec::new();
        for finding in list {
            if !first.iter().any(|seen| seen.item == finding.item) {
                first.push(finding);
            }
        }
        let one = first.len() == 1;
        let items = if one {
            first[0].item.clone()
        } else {
            first
                .iter()
                .map(|finding| format!("{} ({})", finding.item, place(&finding.span)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let reasons = unique(list.iter().map(|finding| finding.reason.clone()));
        let (is_not, is) = if one {
            ("is not a step", "is a step")
        } else {
            ("are not steps", "are steps")
        };
        let head = match cause {
            Cause::NotRun => format!(
                "{items} {is_not} of {alone}: the step block of {module} does not run {}",
                reasons.join(", ")
            ),
            Cause::Outside => format!("{items} {is_not} of {alone}: {}", reasons.join(", and ")),
            Cause::Guard => format!(
                "Talia cannot show that {items} {is} of {alone}: the step block of {module} has {}",
                reasons.join(" and ")
            ),
            Cause::Inside => format!(
                "Talia cannot show that {items} {is} of {alone}: the step block of {module} runs {} only inside another action",
                reasons.join(", ")
            ),
            Cause::Compare => format!(
                "Talia cannot show that {items} {is} of {alone}: Talia cannot compare the arguments of {} with the step block of {module}",
                if one { "this call" } else { "these calls" }
            ),
            Cause::Write | Cause::Apply => {
                let span = &list[0].span;
                let verb = if cause == Cause::Write {
                    format!(
                        "writes {} from outside {key}",
                        unique(first.iter().map(|f| f.item.clone())).join(", ")
                    )
                } else {
                    format!(
                        "applies {}",
                        unique(first.iter().map(|f| f.item.clone())).join(", ")
                    )
                };
                format!(
                    "a step of {} {verb} (first at line {}); Talia cannot show that such a step is a step of {alone}",
                    alone_step::module_name(&span.file),
                    span.line
                )
            }
        };
        format!("{head}; an invariant that holds for {alone} can fail for {key}")
    }
}
