use super::*;
use crate::modules::ConstraintWatch;

pub const INSTANCE_CONSTRAINTS_FLAG: &str = "instance-constraints";

const KEEPS: &str = "TaliaKeepsConstraint";

fn watched(model: &Checked) -> Vec<(&Decl, &ConstraintWatch)> {
    if !model.names.has_constraint_watches() {
        return Vec::new();
    }
    model
        .declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Property(..)))
        .filter_map(|declaration| {
            Some((
                declaration,
                model.names.constraint_watch(&declaration.name)?,
            ))
        })
        .filter(|(_, watch)| !model.names.is_mapped_instance(&watch.path()))
        .collect()
}

fn engine_name(engine: &str) -> &str {
    match engine {
        "tlc" | "parity" => "TLC",
        "symbolic" | "parity-symbolic" => "Z3",
        "apalache" => "Apalache",
        other => other,
    }
}

fn clause(watch: &ConstraintWatch) -> String {
    if watch.action {
        format!("the action constraint {}", watch.text)
    } else {
        format!("the constraint {}", watch.text)
    }
}

fn place(model: &Checked, declaration: &Decl, watch: &ConstraintWatch) -> Span {
    let path = watch.path();
    let first = path.split('.').next().unwrap_or_default();
    model
        .names
        .instance_span(first)
        .cloned()
        .unwrap_or_else(|| declaration.span.clone())
}

fn untested(model: &Checked, declaration: &Decl, watch: &ConstraintWatch, text: String) -> Warning {
    Warning {
        kind: WarningKind::InstanceConstraint,
        message: text,
        source: place(model, declaration, watch),
        value: None,
        places: Vec::new(),
        trace: None,
    }
}

pub fn untested_warnings(model: &Checked, engine: &str) -> Vec<Warning> {
    let mut groups: Vec<(&Decl, &ConstraintWatch, Vec<String>)> = Vec::new();
    for (declaration, watch) in watched(model) {
        match groups
            .iter_mut()
            .find(|(_, first, _)| (first.path(), &first.spec) == (watch.path(), &watch.spec))
        {
            Some((_, _, clauses)) => clauses.push(clause(watch)),
            None => groups.push((declaration, watch, vec![clause(watch)])),
        }
    }
    groups
        .into_iter()
        .map(|(declaration, watch, clauses)| {
            let path = watch.path();
            let module = &watch.module;
            let it = if clauses.len() > 1 { "them" } else { "it" };
            let text = format!(
                "{} did not test {} of {module} (spec {}) on instance {path}. A result of {module} alone holds for {path} only if {path} keeps {it}.\nTo test {it}, add --{INSTANCE_CONSTRAINTS_FLAG} to this command, or use --engine native.",
                engine_name(engine),
                clauses.join(" and "),
                watch.spec,
            );
            untested(model, declaration, watch, text)
        })
        .collect()
}

pub fn watch_jobs<'j>(
    model: &Checked,
    selected: &[Job],
    planned: impl IntoIterator<Item = &'j Job>,
) -> Vec<Job> {
    let watched = watched(model);
    if watched.is_empty() {
        return Vec::new();
    }
    let structural = planned
        .into_iter()
        .filter(|job| job.kind == "structural")
        .collect::<Vec<_>>();
    let mut groups = Vec::new();
    for job in selected {
        if !groups.contains(&(&job.scenario, &job.spec)) {
            groups.push((&job.scenario, &job.spec));
        }
    }
    let mut jobs = Vec::new();
    for (scenario, spec) in groups {
        let Some(base) = structural
            .iter()
            .find(|job| (&job.scenario, &job.spec) == (scenario, spec))
        else {
            continue;
        };
        let prefix = base.name.strip_suffix("__types").unwrap_or(&base.name);
        for (index, (declaration, watch)) in watched.iter().enumerate() {
            let operator = if watch.action {
                crate::plan::global_name(declaration)
            } else {
                format!("{KEEPS}_{index}")
            };
            let check = if watch.action {
                format!("INVARIANT TaliaTypeOK\nPROPERTY {operator}")
            } else {
                format!("INVARIANTS TaliaTypeOK {operator}")
            };
            let mut config = base.config.replacen("INVARIANT TaliaTypeOK", &check, 1);
            if !config
                .lines()
                .any(|line| line.trim() == "CHECK_DEADLOCK FALSE")
            {
                config.push_str("CHECK_DEADLOCK FALSE\n");
            }
            jobs.push(Job {
                name: format!("{prefix}__{}", declaration.name),
                scenario: base.scenario.clone(),
                spec: base.spec.clone(),
                property: declaration.name.clone(),
                kind: if watch.action { "invariant" } else { "reach" }.into(),
                step: watch.action,
                expected: if watch.action {
                    Outcome::Holds
                } else {
                    Outcome::Unreachable
                },
                checked_operator: operator,
                config,
                span: declaration.span.clone(),
                names: base.names.clone(),
                symmetry: base.symmetry.clone(),
                refinement: None,
                constraints: base.constraints.clone(),
                view: base.view.clone(),
                frame: None,
            });
        }
    }
    jobs
}

pub fn watch_build(model: &Checked, build: &mut Build, jobs: Vec<Job>) {
    build.jobs = jobs;
    let Some(end) = build.source.rfind("\n====") else {
        return;
    };
    let operators = watched(model)
        .iter()
        .enumerate()
        .filter(|(_, (_, watch))| !watch.action)
        .map(|(index, (declaration, _))| {
            format!(
                "{KEEPS}_{index} == ~({})\n",
                crate::plan::global_name(declaration)
            )
        })
        .collect::<String>();
    build.source.insert_str(end + 1, &operators);
}

pub fn add_watch_results(
    native_model: &core::Model,
    model: &Checked,
    run: &Report,
    engine: &str,
    report: &mut Report,
) {
    let name = engine_name(engine);
    let mut watched = watched(model);
    watched.sort_by_key(|(_, watch)| watch.action);
    let mut broken = BTreeSet::new();
    for (declaration, watch) in watched {
        let jobs = run
            .jobs
            .iter()
            .filter(|job| job.property == declaration.name)
            .collect::<Vec<_>>();
        if jobs.is_empty() {
            continue;
        }
        let path = watch.path();
        let found = jobs.iter().find_map(|job| {
            matches!(job.actual, Actual::Witness | Actual::Counterexample)
                .then_some(job.trace.clone().map(|trace| (*job, trace)))
                .flatten()
        });
        if let Some((job, trace)) = found
            && let Some(warning) = explore::engine_break_warning(
                native_model,
                model,
                &job.scenario,
                &declaration.name,
                trace,
            )
        {
            if broken.insert((path, watch.spec.clone())) {
                report.warnings.push(warning);
            }
            continue;
        }
        let what = format!(
            "{} of {} (spec {}) on instance {path}",
            clause(watch),
            watch.module,
            watch.spec
        );
        let unfinished = jobs.iter().find(|job| {
            !matches!(
                job.actual,
                Actual::Holds
                    | Actual::Unreachable
                    | Actual::BoundedHolds
                    | Actual::BoundedUnreachable
            )
        });
        if let Some(job) = unfinished {
            let reason = match job.actual {
                Actual::Witness | Actual::Counterexample => {
                    "it reports a break, and Talia cannot read its trace".to_string()
                }
                _ => job
                    .error
                    .clone()
                    .unwrap_or_else(|| job.actual.name().to_string())
                    .replace('\n', " "),
            };
            let text = format!(
                "{name} did not finish the test of {what}: {reason}.\nTo test it, use --engine native."
            );
            report
                .warnings
                .push(untested(model, declaration, watch, text));
            continue;
        }
        let bound = jobs
            .iter()
            .filter(|job| {
                matches!(
                    job.actual,
                    Actual::BoundedHolds | Actual::BoundedUnreachable
                )
            })
            .filter_map(|job| job.bound)
            .min();
        report.clauses.push(match bound {
            Some(length) => format!("{name}: no break of {what} up to length {length}"),
            None => format!("{name}: no break of {what}"),
        });
    }
}
