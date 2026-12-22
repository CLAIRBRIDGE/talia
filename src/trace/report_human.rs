use super::*;

impl Report {
    pub fn human(&self) -> String {
        self.human_colored(false)
    }

    pub fn human_colored(&self, color: bool) -> String {
        let paint = Paint::new(color);
        let warn = paint.info("warning:");
        let mut out = String::new();
        let shown = |job: &&JobReport| job.reason.as_deref() != Some("not selected");
        if let Some(selection) = &self.selection
            && !selection.property.is_empty()
        {
            let all = self
                .jobs
                .iter()
                .map(|job| job.property.as_str())
                .collect::<BTreeSet<_>>();
            let checked = self
                .jobs
                .iter()
                .filter(shown)
                .map(|job| job.property.as_str())
                .collect::<BTreeSet<_>>();
            out.push_str(&format!(
                "checking {} of {} properties (--property {})\n",
                checked.len(),
                all.len(),
                selection.property.join(", ")
            ));
        }
        if let Some(bound) = &self.bound {
            out.push_str(&bound.human());
            out.push('\n');
        }
        let mut hidden_reads: Vec<(String, Vec<&Warning>)> = Vec::new();
        for warning in &self.warnings {
            if warning.kind == WarningKind::FingerprintCollision {
                continue;
            }
            if warning.kind == WarningKind::ViewHidesState {
                let view = hidden_view(&self.names.translate_text(&warning.message));
                match hidden_reads.iter_mut().find(|(name, _)| *name == view) {
                    Some((_, list)) => list.push(warning),
                    None => hidden_reads.push((view, vec![warning])),
                }
                continue;
            }
            if warning.kind == WarningKind::OutsideTlcRange {
                let mut value = warning
                    .value
                    .clone()
                    .expect("outside-TLC-range warning has a value");
                translate_value(&mut value, &self.names);
                out.push_str(&format!(
                    "{warn} values exceed TLC's 32-bit range (first at {}, value {}); TLC cannot cross-check this model\n",
                    paint.dim(&format!(
                        "{}:{}:{}",
                        short_file(&warning.source.file),
                        warning.source.line,
                        warning.source.column
                    )),
                    value.human()
                ));
            } else if warning.kind == WarningKind::ClockNotRepeatable {
                out.push_str(&format!("{warn} {}\n", warning.message));
            } else if matches!(
                warning.kind,
                WarningKind::UnusedScenario
                    | WarningKind::LazyValue
                    | WarningKind::UnreadArgument
                    | WarningKind::UnreachedStage
                    | WarningKind::RefinementConstraint
                    | WarningKind::InstanceConstraint
                    | WarningKind::ViewHidesState
                    | WarningKind::EnabledNotStep
                    | WarningKind::EvaluationOrder
                    | WarningKind::NonCanonicalMembership
                    | WarningKind::NonCanonicalPrecedence
                    | WarningKind::NonCanonicalPrime
            ) {
                let translated = warning.shown_message(&self.names);
                let (message, help) = translated.split_once('\n').unwrap_or((&translated, ""));
                out.push_str(&format!(
                    "{warn} {message} {}\n",
                    paint.dim(&format!(
                        "({}:{})",
                        short_file(&warning.source.file),
                        warning.source.line
                    ))
                ));
                if !help.is_empty() {
                    out.push_str(&paint.dim(help));
                    out.push('\n');
                }
                if let Some(trace) = &warning.trace {
                    push_warning_trace(trace, &self.names, paint, &mut out);
                }
            } else {
                out.push_str(&format!(
                    "{warn} {} {}\n",
                    self.names.translate_text(&warning.message),
                    paint.dim(&format!(
                        "({}:{})",
                        short_file(&warning.source.file),
                        warning.source.line
                    ))
                ));
            }
        }
        for (view, list) in hidden_reads {
            let translated = self.names.translate_text(&list[0].message);
            let (message, help) = translated.split_once('\n').unwrap_or((&translated, ""));
            let place = paint.dim(&format!(
                "({}:{})",
                short_file(&list[0].source.file),
                list[0].source.line
            ));
            if list.len() > 1 {
                let first = message
                    .split(": the search keeps")
                    .next()
                    .unwrap_or(message);
                out.push_str(&format!(
                    "{warn} {} places read state that view {view} hides; the first: {first} {place}; the JSON report lists each\n",
                    list.len()
                ));
                continue;
            }
            out.push_str(&format!("{warn} {message} {place}\n"));
            if !help.is_empty() {
                out.push_str(&paint.dim(help));
                out.push('\n');
            }
        }
        for clause in &self.clauses {
            out.push_str(clause);
            out.push('\n');
        }
        let mut groups: Vec<(&str, &str, Vec<&JobReport>)> = Vec::new();
        let mut group_index = BTreeMap::new();
        for job in &self.jobs {
            let key = (job.spec.as_str(), job.scenario.as_str());
            let index = *group_index.entry(key).or_insert_with(|| {
                groups.push((key.0, key.1, Vec::new()));
                groups.len() - 1
            });
            groups[index].2.push(job);
        }
        let several_groups = groups.len() > 1;
        let label = |property: &str, scenario: &str, spec: &str| {
            let name = paint.bold(&self.result_name(property));
            if several_groups {
                format!("{name} ({})", self.group_name(spec, scenario))
            } else {
                name
            }
        };
        if let Some(comparison) = &self.comparison
            && !comparison.tlc_cannot_check.is_empty()
        {
            let names = comparison
                .tlc_cannot_check
                .iter()
                .map(|job| label(&job.property, &job.scenario, &job.spec))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "TLC cannot check ({}): {names}\n",
                comparison.tlc_cannot_check_count
            ));
        }
        if let Some(comparison) = &self.comparison {
            for job in &comparison.engines_disagree {
                out.push_str(&format!(
                    "engines disagree: {}{}\n",
                    label(&job.property, &job.scenario, &job.spec),
                    job.reason
                        .as_ref()
                        .map_or_else(String::new, |reason| format!(": {reason}"))
                ));
            }
        }
        if let Some(symbolic) = self
            .comparison
            .as_ref()
            .and_then(|comparison| comparison.symbolic.as_ref())
            && !symbolic.inconclusive.is_empty()
        {
            let names = symbolic
                .inconclusive
                .iter()
                .map(|job| label(&job.property, &job.scenario, &job.spec))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "Inconclusive, an engine timed out ({}): {names}\n",
                symbolic.inconclusive_count
            ));
        }
        let engines = self
            .jobs
            .iter()
            .filter(shown)
            .map(|job| job.engine.as_str())
            .collect::<BTreeSet<_>>();
        let several_engines = engines.len() > 1;
        let unsupported = super::report_results::UnsupportedJobs::new(self.comparison.as_ref());
        let prepared = groups
            .into_iter()
            .map(|(spec, scenario, members)| {
                let printed = members
                    .iter()
                    .copied()
                    .filter(shown)
                    .filter(|job| !super::report_results::in_deadlock_block(job))
                    .collect();
                let results = logical_result_groups(printed)
                    .into_iter()
                    .flat_map(|jobs| {
                        self.human_results(&jobs, several_engines, &unsupported, paint)
                    })
                    .collect::<Vec<_>>();
                (spec, scenario, members, results)
            })
            .collect::<Vec<_>>();
        let column = prepared
            .iter()
            .flat_map(|(_, _, _, results)| results)
            .map(|result| visible_width(&result.line))
            .filter(|width| *width <= 72)
            .max()
            .unwrap_or(0)
            + 5;
        let mut first_group = true;
        for (spec, scenario, members, results) in prepared {
            if !members.iter().any(shown) {
                continue;
            }
            if !first_group {
                out.push('\n');
            }
            first_group = false;
            let counts = self.group_counts(&members, paint);
            let file = members
                .iter()
                .find(|job| job.property == "<structural>")
                .or_else(|| members.first())
                .map(|job| short_file(&job.source.file))
                .unwrap_or_default();
            out.push_str(&format!(
                "{file}, {}{}\n",
                self.group_name(spec, scenario),
                counts.header
            ));
            if let Some(sites) = &counts.sites {
                out.push_str(&format!("  most transitions: {sites}\n"));
            }
            out.push_str(&self.deadlock_block(&members, paint));
            let mut reported_errors = BTreeSet::new();
            for result in results {
                let width = visible_width(&result.line);
                out.push_str(&result.line);
                out.push_str(&" ".repeat(column.saturating_sub(width).max(2)));
                out.push_str(&paint.dim(&format!(
                    "{}:{}",
                    short_file(&result.source.source.file),
                    result.source.source.line
                )));
                out.push('\n');
                match result.details {
                    HumanDetails::One { job, trace_engine } => {
                        self.result_details(
                            job,
                            &counts,
                            trace_engine,
                            &mut reported_errors,
                            paint,
                            &mut out,
                        );
                    }
                    HumanDetails::Each(jobs) => {
                        for job in jobs {
                            let mut details = String::new();
                            self.result_details(
                                job,
                                &counts,
                                Some(job.engine.as_str()),
                                &mut reported_errors,
                                paint,
                                &mut details,
                            );
                            if !details.is_empty() {
                                out.push_str(&format!("  {} details:\n", job.engine));
                                for line in details.lines() {
                                    out.push_str(&format!("  {line}\n"));
                                }
                            }
                        }
                    }
                }
            }
        }
        for warning in &self.warnings {
            if warning.kind == WarningKind::FingerprintCollision {
                let (number, meaning) = warning
                    .message
                    .split_once('\n')
                    .unwrap_or((&warning.message, ""));
                out.push_str(&format!(
                    "{number}\n{}\n",
                    paint.dim(&format!("  {meaning}"))
                ));
            }
        }
        if let Some(stopped) = &self.stopped {
            let line = if stopped.fails {
                format!(
                    "The search stopped at {}; the run does not pass.",
                    stopped.cause
                )
            } else {
                format!("The search stopped at {}.", stopped.cause)
            };
            out.push_str(&paint.info(&line));
            out.push('\n');
        }
        out
    }
}

fn logical_result_groups(jobs: Vec<&JobReport>) -> Vec<Vec<&JobReport>> {
    let mut groups: Vec<Vec<&JobReport>> = Vec::new();
    let mut indices = BTreeMap::new();
    for job in jobs {
        let key = (&job.spec, &job.scenario, &job.property);
        let index = *indices.entry(key).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[index].push(job);
    }
    groups
}

pub(super) struct HumanResult<'a> {
    pub(super) line: String,
    pub(super) source: &'a JobReport,
    pub(super) details: HumanDetails<'a>,
}

pub(super) enum HumanDetails<'a> {
    One {
        job: &'a JobReport,
        trace_engine: Option<&'a str>,
    },
    Each(Vec<&'a JobReport>),
}

fn hidden_view(message: &str) -> String {
    message
        .split_once("which view ")
        .and_then(|(_, rest)| rest.split_once(" hides"))
        .map_or_else(String::new, |(view, _)| view.to_string())
}
