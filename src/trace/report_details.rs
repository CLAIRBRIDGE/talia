use super::*;

impl Report {
    pub(super) fn result_details(
        &self,
        internal_job: &JobReport,
        counts: &GroupCounts,
        trace_engine: Option<&str>,
        reported_errors: &mut BTreeSet<(String, String)>,
        paint: Paint,
        out: &mut String,
    ) {
        let job = display_job(internal_job.clone(), &self.names);
        if let Some(states) = job.states
            && counts
                .states
                .iter()
                .any(|(engine, reference)| *engine == job.engine && *reference != Some(states))
        {
            out.push_str(&format!(
                "  {} ({})\n",
                counted(states, "state"),
                job.engine
            ));
        }
        if let Some(symmetry) = &job.symmetry {
            if let Some(reason) = &symmetry.not_applied {
                out.push_str(&format!(
                    "  symmetry not applied: {reason} (group size {})\n",
                    grouped(symmetry.group_size)
                ));
            } else {
                let orbits = symmetry
                    .orbits
                    .map(grouped)
                    .unwrap_or_else(|| "unknown".into());
                let method = if symmetry.annotated_quotient {
                    "Emerson and Sistla annotated quotient"
                } else {
                    "orbits"
                };
                out.push_str(&format!(
                    "  symmetry: {method} (group size {}, {orbits} orbits)\n",
                    grouped(symmetry.group_size)
                ));
            }
        }
        if internal_job.reason.as_deref() == Some(TAUTOLOGY_REASON) {
            out.push_str(&format!("  {TAUTOLOGY_LINE}\n"));
        }
        if internal_job.reason.as_deref() == Some(STOPPED_NOT_CHECKED_REASON) {
            out.push_str(&format!("  {STOPPED_NOT_CHECKED_LINE}\n"));
        }
        if let Some(reason) = &job.reason
            && reason.starts_with(STRUCTURAL_COVERAGE_INCOMPLETE)
        {
            out.push_str(&format!("  {reason}\n"));
        }
        let knowledge = internal_job.deadlock_knowledge();
        let witnesses = !job.index_results.is_empty() && internal_job.actual == Actual::Witness;
        if let Some(trace) = job
            .trace
            .as_ref()
            .filter(|_| knowledge.is_none() && !witnesses)
        {
            if let Some(engine) = trace_engine {
                out.push_str(&format!("  trace ({engine}):\n"));
            }
            push_trace_steps(trace, &job.forms, paint, out);
            self.push_replay_line(internal_job, paint, out);
        }
        for (part, internal) in job.index_results.iter().zip(&internal_job.index_results) {
            if let Some(trace) = part
                .trace
                .as_ref()
                .filter(|_| part.actual == Actual::Witness)
            {
                let name = paint.bold(&part.property);
                out.push_str(&format!("  witness of {name}:\n"));
                push_trace_steps(trace, &part.forms, paint, out);
                self.push_replay_line(internal, paint, out);
            }
        }
        if knowledge == Some(DEADLOCK_NOT_CHECKED_HOLDS) {
            out.push_str(&format!(
                "  {}\n",
                paint.dim("With `allow Deadlock`, this property holds.")
            ));
        } else if knowledge == Some(DEADLOCK_NOT_CHECKED_FAILS) {
            out.push_str(&format!(
                "  {}\n",
                paint.dim("With `allow Deadlock`, this property has a counterexample.")
            ));
        }
        if let Some(diagnosis) = &job.diagnosis {
            for line in diagnosis.human() {
                out.push_str(&format!("  {} {line}\n", paint.info("diagnosis:")));
            }
        }
        for dependency in &job.depends_on {
            out.push_str(&format!(
                "  {}, {}\n",
                dependency.human_painted(paint),
                paint.dim(&format!(
                    "{}:{}",
                    short_file(&dependency.source.file),
                    dependency.source.line
                ))
            ));
        }
        if let Some(note) = &job.dependency_note {
            out.push_str(&format!("  {}\n", paint.dim(&format!("note: {note}"))));
        }
        if let Some(error) = &job.error
            && ((job.actual != Actual::ToolError && knowledge.is_none())
                || reported_errors.insert((job.engine.clone(), error.clone())))
        {
            out.push_str(&format!("  {error}\n"));
        }
    }
}

pub(super) fn push_warning_trace(
    trace: &Trace,
    names: &crate::modules::NameTable,
    paint: Paint,
    out: &mut String,
) {
    let mut trace = trace.clone();
    let forms = trace
        .steps
        .iter_mut()
        .map(|step| translate_step(step, names))
        .collect::<Vec<_>>();
    push_trace_steps(&trace, &forms, paint, out);
}

pub(super) fn push_trace_steps(trace: &Trace, forms: &[StepForm], paint: Paint, out: &mut String) {
    let forms = (forms.len() == trace.steps.len()).then_some(forms);
    for (position, step) in trace.steps.iter().enumerate() {
        let call = forms.map_or_else(|| step.action.human(), |forms| forms[position].call.clone());
        let call = if step.initial || !step.action.name.is_empty() {
            call
        } else {
            paint.dim("(action not known)")
        };
        let location = step
            .action
            .source
            .as_ref()
            .map(|source| {
                let place = format!("({}:{})", short_file(&source.file), source.line);
                format!(" {}", paint.dim(&place))
            })
            .unwrap_or_default();
        let branch = step
            .branch
            .as_ref()
            .map(|branch| format!(" [{branch}]"))
            .unwrap_or_default();
        out.push_str(&format!(
            "  {}{branch}{}\n",
            paint.bold(&format!("{} {call}", step.index)),
            location
        ));
        if step.changes.is_empty() {
            out.push_str("     (no state changes)\n");
        } else {
            for change in &step.changes {
                out.push_str(&format!("     {}\n", change.human(paint)));
            }
        }
        if let Some(fits) = &step.fits {
            out.push_str(&format!("     {}\n", paint.dim(&format!("fits {fits}"))));
        }
    }
    match trace.end {
        Some(TraceEnd::Loop { step }) => {
            out.push_str(&format!(
                "  {}\n",
                paint.red(&format!("↺ loops to step {step}"))
            ));
        }
        Some(TraceEnd::Stuttering { step }) => {
            out.push_str(&format!(
                "  {}\n",
                paint.red(&format!("↺ stutters forever from step {step}"))
            ));
        }
        None => {}
    }
}
