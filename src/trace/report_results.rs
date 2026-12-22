use super::*;

pub(super) struct UnsupportedJobs<'a> {
    jobs: std::collections::HashSet<(&'a str, &'a str, &'a str)>,
    #[cfg(test)]
    visits: std::cell::Cell<usize>,
}

impl<'a> UnsupportedJobs<'a> {
    pub(super) fn new(comparison: Option<&'a ComparisonSummary>) -> Self {
        let mut result = Self {
            jobs: Default::default(),
            #[cfg(test)]
            visits: std::cell::Cell::new(0),
        };
        for job in comparison
            .into_iter()
            .flat_map(|value| &value.tlc_cannot_check)
        {
            #[cfg(test)]
            result.visits.set(result.visits.get() + 1);
            result
                .jobs
                .insert((&job.property, &job.scenario, &job.spec));
        }
        result
    }

    fn contains(&self, job: &JobReport) -> bool {
        #[cfg(test)]
        self.visits.set(self.visits.get() + 1);
        self.jobs.contains(&(
            job.property.as_str(),
            job.scenario.as_str(),
            job.spec.as_str(),
        ))
    }
}

impl Report {
    pub(super) fn human_results<'a>(
        &self,
        jobs: &[&'a JobReport],
        several_engines: bool,
        unsupported: &UnsupportedJobs<'_>,
        paint: Paint,
    ) -> Vec<HumanResult<'a>> {
        if jobs.iter().any(|job| {
            self.comparison
                .as_ref()
                .is_some_and(|comparison| comparison.inconclusive(job))
        }) {
            return self.separate_human_results(jobs, several_engines, unsupported, paint);
        }
        let ran = jobs
            .iter()
            .copied()
            .filter(|job| self.engine_ran(job, unsupported))
            .collect::<Vec<_>>();
        if ran.len() >= 2 && ran.iter().all(|job| job.actual == ran[0].actual) {
            let representative = ran
                .iter()
                .find(|job| job.engine == "native")
                .copied()
                .unwrap_or(ran[0]);
            let traces_differ = ran.iter().any(|job| job.trace != ran[0].trace);
            return vec![HumanResult {
                line: self.result_line(representative, unsupported, paint),
                source: representative,
                details: HumanDetails::One {
                    job: representative,
                    trace_engine: traces_differ.then_some(representative.engine.as_str()),
                },
            }];
        }
        if ran.len() >= 2 && ran.iter().any(|job| job.no_deadlock_check()) {
            return self.separate_human_results(&ran, several_engines, unsupported, paint);
        }
        if ran.len() >= 2 {
            let named = ran
                .iter()
                .find(|job| job.index_name.is_some())
                .copied()
                .unwrap_or(ran[0]);
            let name = paint.bold(&self.job_name(named));
            let outcomes = ran
                .iter()
                .map(|job| format!("{} {}", job.engine, job.actual.name()))
                .collect::<Vec<_>>()
                .join(", ");
            return vec![HumanResult {
                line: format!("{} {name}: {outcomes}", paint.fail("✗")),
                source: ran[0],
                details: HumanDetails::Each(ran),
            }];
        }
        let displayed = if ran.len() == 1 { ran } else { jobs.to_vec() };
        self.separate_human_results(&displayed, several_engines, unsupported, paint)
    }

    pub(super) fn separate_human_results<'a>(
        &self,
        jobs: &[&'a JobReport],
        several_engines: bool,
        unsupported: &UnsupportedJobs<'_>,
        paint: Paint,
    ) -> Vec<HumanResult<'a>> {
        jobs.iter()
            .copied()
            .map(|job| {
                let mut line = self.result_line(job, unsupported, paint);
                if several_engines {
                    line.push_str(&format!(" ({})", job.engine));
                }
                HumanResult {
                    line,
                    source: job,
                    details: HumanDetails::One {
                        job,
                        trace_engine: None,
                    },
                }
            })
            .collect()
    }

    pub(super) fn engine_ran(&self, job: &JobReport, unsupported: &UnsupportedJobs<'_>) -> bool {
        job.actual != Actual::NotChecked && !(job.engine == "tlc" && unsupported.contains(job))
    }

    pub(super) fn result_name(&self, property: &str) -> String {
        if property == "<structural>" {
            "types and ranges".into()
        } else {
            self.names.display(property).into()
        }
    }

    pub(super) fn job_name(&self, job: &JobReport) -> String {
        self.result_name(job.index_name.as_deref().unwrap_or(&job.property))
    }

    pub(super) fn group_name(&self, spec: &str, scenario: &str) -> String {
        let spec_name = self.names.display(spec);
        if scenario == spec {
            format!("spec {spec_name}")
        } else {
            format!(
                "spec {spec_name}, scenario {}",
                self.names.display(scenario)
            )
        }
    }

    pub(super) fn result_line(
        &self,
        internal_job: &JobReport,
        unsupported: &UnsupportedJobs<'_>,
        paint: Paint,
    ) -> String {
        if let Some(stop) = &internal_job.incomplete {
            return format!("stopped at {} states (incomplete)", stop.states);
        }
        if internal_job.actual == Actual::NotRun {
            return format!(
                "{} {}: not run",
                paint.info("•"),
                paint.bold(&self.job_name(internal_job))
            );
        }
        let tlc_cannot_check = internal_job.engine == "tlc" && unsupported.contains(internal_job);
        let inconclusive = self
            .comparison
            .as_ref()
            .is_some_and(|comparison| comparison.inconclusive_row(internal_job));
        let job = internal_job;
        let name = paint.bold(&self.job_name(internal_job));
        let (fail, info) = (paint.fail("✗"), paint.info("•"));
        let plural = internal_job.property == "<structural>";
        let actual = match (&job.actual, job.bound) {
            (Actual::InductiveHolds, _) => "inductive: proved".into(),
            (Actual::NotInductive, _) => {
                "not inductive (counterexample to induction; this is not a reachable bug)".into()
            }
            (Actual::BoundedHolds, Some(bound)) if job.kind == "temporal" => {
                format!("no counterexample up to {bound} steps")
            }
            (Actual::BoundedHolds, Some(bound)) => {
                format!("bounded to length {bound}: no violation")
            }
            (Actual::BoundedUnreachable, Some(bound)) => {
                format!("bounded to length {bound}: no witness")
            }
            _ => job.actual.name().to_string(),
        };
        let verb = match job.actual {
            Actual::Holds if plural => "hold".into(),
            Actual::Holds => "holds".into(),
            Actual::InductiveHolds if plural => "hold (inductive: proved)".into(),
            Actual::InductiveHolds => "holds (inductive: proved)".into(),
            Actual::Witness => "is reachable".into(),
            Actual::Unreachable => "is unreachable".into(),
            Actual::Counterexample if plural => "have a counterexample".into(),
            Actual::Counterexample => "has a counterexample".into(),
            Actual::Deadlock if plural => "reach a deadlock".into(),
            Actual::Deadlock => "reaches a deadlock".into(),
            _ => actual.clone(),
        };
        if tlc_cannot_check {
            format!("{info} {name}: TLC cannot check")
        } else if inconclusive {
            format!("{info} {name}: inconclusive, got {actual}")
        } else if job.informative() {
            format!("{info} {name}: {actual}")
        } else if let Some(line) = job
            .view
            .as_ref()
            .and_then(|mark| super::view_gate::conditional_line(job, mark, &name, &actual, paint))
        {
            line
        } else if job.matched {
            format!("{} {name} {verb}", paint.pass("✓"))
        } else if job.no_deadlock_check() {
            format!(
                "{fail} {name}: expected {}; {}",
                job.expected,
                paint.red("Z3 does not check deadlocks")
            )
        } else if job.bounded_miss() {
            let found = job.bound.map_or_else(
                || "found none".to_string(),
                |bound| format!("found none to length {bound}"),
            );
            format!(
                "{fail} {name}: expected {}, {}",
                job.expected,
                paint.red(&found)
            )
        } else if let Some(knowledge) = job.deadlock_knowledge() {
            format!("{fail} {name}: {}", deadlock_line(job, knowledge))
        } else if job.reason.as_deref() == Some(DEADLOCK_REACHABLE) {
            format!("{fail} {name} {verb}")
        } else if job.search_stopped() {
            format!(
                "{fail} {name}: expected {}, got {}, and the search stopped",
                job.expected,
                paint.red(&actual)
            )
        } else {
            format!(
                "{fail} {name}: expected {}, got {}",
                job.expected,
                paint.red(&actual)
            )
        }
    }

    pub(super) fn deadlock_block(&self, members: &[&JobReport], paint: Paint) -> String {
        let reporting = || {
            members
                .iter()
                .copied()
                .filter(|job| job.deadlock_knowledge().is_some())
        };
        let Some(first) = reporting().find(|job| job.trace.is_some()) else {
            return String::new();
        };
        let unexpected = reporting().any(|job| job.expected != "Deadlock");
        let mark = if unexpected {
            paint.fail("✗ deadlock:")
        } else {
            format!("{} deadlock:", paint.info("•"))
        };
        let mut out = format!("{mark} no action is enabled in the last state\n");
        let shown = display_job(first.clone(), &self.names);
        if let Some(trace) = &shown.trace {
            push_trace_steps(trace, &shown.forms, paint, &mut out);
            self.push_replay_line(first, paint, &mut out);
        }
        if unexpected {
            out.push_str(&format!(
                "  {}\n",
                paint.dim("If this stop is correct, add `allow Deadlock` to the spec.")
            ));
        }
        out
    }
}

pub(super) fn in_deadlock_block(job: &JobReport) -> bool {
    job.property == "<structural>"
        && job.deadlock_knowledge().is_some()
        && !job.matched
        && !job.search_stopped()
}

fn deadlock_line(job: &JobReport, knowledge: &str) -> String {
    let states = counted(job.states.unwrap_or(0), "state");
    let stopped = job.search_stopped();
    let blocks = |what: &str, result: &str| match (stopped, job.expected == "Deadlock") {
        (false, _) => format!("{what} in {states}, but the deadlock blocks a {result}"),
        (true, true) => format!("{what} in {states} before the search stopped"),
        (true, false) => format!(
            "{what} in {states} before the search stopped, and the deadlock blocks a {result}"
        ),
    };
    if knowledge == DEADLOCK_NO_FAILURE {
        blocks("no failure", "pass")
    } else if knowledge == DEADLOCK_NO_WITNESS {
        blocks("no witness", "result")
    } else if stopped {
        "not checked because of the deadlock, and the search stopped".into()
    } else {
        "not checked because of the deadlock".into()
    }
}

pub(super) fn short_file(path: &str) -> std::borrow::Cow<'_, str> {
    let name = |path| {
        Path::new(path)
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or(path)
    };
    if !path.ends_with(']') {
        return name(path).into();
    }
    path.split('[')
        .map(name)
        .collect::<Vec<_>>()
        .join("[")
        .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_short_file_keeps_the_label_of_an_instance_at_each_depth() {
        for (path, short) in [
            ("main.tal", "main.tal"),
            ("/a/b/main.tal", "main.tal"),
            ("cell.tal[main.tal::cs]", "cell.tal[main.tal::cs]"),
            ("/a/b/cell.tal[/a/b/main.tal::cs]", "cell.tal[main.tal::cs]"),
            (
                "/a/lib/cell.tal[/a/outer.tal[/a/main.tal::os]::bs]",
                "cell.tal[outer.tal[main.tal::os]::bs]",
            ),
            ("lib/cell.tal[main.tal::a]", "cell.tal[main.tal::a]"),
        ] {
            assert_eq!(short_file(path), short);
        }
    }

    #[test]
    fn audit31_unsupported_membership_is_linear_and_uses_full_identity() {
        let checked = crate::check::check(crate::parser::parse("report.tal",
            "state x: Bool\ninit { x = False }\nstep { next {} }\ninvariant safe { x == x }\nspec main {}\n").unwrap()).unwrap();
        let compilation = crate::backend::compile(&checked, "Model").unwrap();
        let mut report = unavailable_report(
            &compilation.artifacts.jobs,
            &checked,
            "tlc",
            None,
            "unavailable",
        );
        let template = report.jobs[0].clone();
        report.jobs = (0..100)
            .map(|i| {
                let mut job = template.clone();
                job.property = format!("p{i}");
                job
            })
            .collect();
        report.comparison = Some(ComparisonSummary {
            tlc_cannot_check_count: 100,
            tlc_cannot_check: report
                .jobs
                .iter()
                .map(|job| ComparisonJob {
                    property: job.property.clone(),
                    scenario: job.scenario.clone(),
                    spec: job.spec.clone(),
                    reason: None,
                })
                .collect(),
            engines_disagree_count: 0,
            engines_disagree: vec![],
            symbolic: None,
        });
        let index = UnsupportedJobs::new(report.comparison.as_ref());
        for _ in 0..24 {
            for job in &report.jobs {
                assert!(!report.engine_ran(job, &index));
                assert!(
                    report
                        .result_line(job, &index, Paint::new(false))
                        .contains("TLC cannot check")
                );
            }
        }
        assert_eq!(index.visits.get(), 100 + 24 * 100 * 2);
        let mut different = report.jobs[0].clone();
        different.scenario.push('x');
        assert!(!index.contains(&different));
        different = report.jobs[0].clone();
        different.spec.push('x');
        assert!(!index.contains(&different));
        assert_eq!(
            report
                .human()
                .lines()
                .filter(|line| line.contains("• p") && line.contains("TLC cannot check"))
                .count(),
            100
        );
    }
}
