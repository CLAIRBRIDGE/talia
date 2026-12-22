use super::*;

pub(crate) type WitnessCheck<'a> = &'a dyn Fn(&JobReport) -> Option<bool>;

impl Report {
    pub(crate) fn join_indexed_reaches(&mut self, check: WitnessCheck<'_>) {
        let names = self.names.clone();
        let part = |job: &JobReport| names.indexed_reach_parent(&job.property).is_some();
        let empty = |job: &JobReport| {
            job.kind == "reach"
                && names
                    .indexed_reach_properties(&job.property, &job.scenario)
                    .is_some_and(<[String]>::is_empty)
        };
        if !self.jobs.iter().any(|job| part(job) || empty(job)) {
            return;
        }
        let key = |job: &JobReport| {
            (
                names.job_owner(&job.property).to_string(),
                job.scenario.clone(),
                job.spec.clone(),
                job.engine.clone(),
            )
        };
        let mut groups = BTreeMap::<_, Vec<JobReport>>::new();
        for job in self.jobs.iter().filter(|job| part(job)) {
            groups.entry(key(job)).or_default().push(job.clone());
        }
        groups.retain(|(function, scenario, ..), parts| {
            let wanted = names
                .indexed_reach_properties(function, scenario)
                .unwrap_or_default();
            let mut found = parts.iter().map(|job| &job.property).collect::<Vec<_>>();
            found.sort();
            found.dedup();
            let unselected = |job: &JobReport| job.reason.as_deref() == Some("not selected");
            let mixed = parts.iter().any(unselected) && !parts.iter().all(unselected);
            let complete = found.len() == parts.len()
                && wanted.len() == parts.len()
                && wanted.iter().all(|name| found.contains(&name))
                && !mixed;
            if complete {
                parts.sort_by_key(|job| wanted.iter().position(|name| name == &job.property));
            }
            complete
        });
        let mut jobs = Vec::with_capacity(self.jobs.len());
        let mut done = BTreeSet::new();
        for mut job in std::mem::take(&mut self.jobs) {
            if empty(&job) {
                empty_index_set(&mut job);
                jobs.push(job);
            } else if !part(&job) {
                jobs.push(job);
            } else if let Some((key, parts)) = groups.remove_entry(&key(&job)) {
                jobs.push(joined(&names, &key.0, parts, check));
                done.insert(key);
            } else if !done.contains(&key(&job)) {
                jobs.push(job);
            }
        }
        self.jobs = jobs;
    }
}

fn empty_index_set(job: &mut JobReport) {
    if matches!(
        job.actual,
        Actual::Witness | Actual::Unreachable | Actual::BoundedUnreachable
    ) && job.incomplete.is_none()
    {
        job.actual = Actual::Witness;
        job.trace = None;
        job.error = None;
        job.reason = Some(TAUTOLOGY_REASON.into());
        job.matched = job.expected == "Witness";
    }
}

fn joined(
    names: &crate::modules::NameTable,
    function: &str,
    mut parts: Vec<JobReport>,
    check: WitnessCheck<'_>,
) -> JobReport {
    let label = |job: &JobReport| {
        names
            .indexed_reach_label(&job.property)
            .unwrap_or(&job.property)
            .to_string()
    };
    for part in &mut parts {
        if part.actual != Actual::Witness {
            continue;
        }
        let fault = if part.trace.is_none() {
            Some("has no trace on this engine")
        } else {
            match check(part) {
                Some(true) => None,
                Some(false) => Some("has a trace that does not end in a state where it holds"),
                None => Some("has a trace that the native replay cannot read"),
            }
        };
        if let Some(fault) = fault {
            part.actual = Actual::NotChecked;
            part.matched = false;
            part.trace = None;
            part.error = Some(format!(
                "not decided: the witness of {} {fault}",
                label(part)
            ));
        }
    }
    let uniform = parts.iter().all(|part| {
        part.trace.is_none()
            && !matches!(
                part.actual,
                Actual::Unreachable | Actual::BoundedUnreachable
            )
            && (&part.actual, &part.error, &part.reason)
                == (&parts[0].actual, &parts[0].error, &parts[0].reason)
    });
    let decider = parts
        .iter()
        .position(|part| part.actual == Actual::Unreachable)
        .or_else(|| parts.iter().position(|part| part.actual != Actual::Witness));
    let mut job = parts[decider.unwrap_or(0)].clone();
    job.property = function.to_string();
    match decider {
        None => {
            job.trace = parts[0].trace.clone();
            job.matched = parts.iter().all(|part| part.matched);
            job.incomplete = parts.iter().find_map(|part| part.incomplete.clone());
        }
        Some(_) if uniform => return job,
        Some(decider) => job.index_name = Some(label(&parts[decider])),
    }
    job.index_results = parts;
    job
}
