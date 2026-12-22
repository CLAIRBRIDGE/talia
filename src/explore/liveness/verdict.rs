use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn product_verdict<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
    store: &FormulaStore<'_, 'a>,
    (atoms, steps): (&AtomValues<'a>, &StepValues<'a>),
    automaton: &Automaton,
    product: &mut Product<'a>,
    full: &[Vec<u32>],
    disjunct: &acceptance_conditions::Disjunct,
    stats: &mut acceptance::PrefixStats,
) -> LivenessResult {
    let responses =
        match acceptance_conditions::responses(store, product, graph, atoms, steps, disjunct) {
            Ok(responses) => responses,
            Err(_) if timed_out(graph) => return timeout(),
            Err(error) => return body_failed(graph, error),
        };
    let recurring =
        match acceptance_conditions::restrict(store, product, graph, atoms, steps, disjunct) {
            Ok(recurring) => recurring,
            Err(_) if timed_out(graph) => return timeout(),
            Err(error) => return body_failed(graph, error),
        };
    let plan = if let Some(group) = &graph.symmetry {
        match classify_fairness(explorer, job, group) {
            Ok(Some(plan)) => plan,
            Ok(None) => unreachable!("annotated quotient preflight accepted this fairness"),
            Err(error) => return failed(error.to_string()),
        }
    } else {
        match fairness(explorer, &job.scenario, &job.spec) {
            Ok((direct, groups)) => FairnessPlan {
                direct,
                threaded: vec![],
                groups,
            },
            Err(error) => return failed(error.to_string()),
        }
    };
    let component = match acceptance::accepting_component_with_conditions(
        store,
        automaton,
        product,
        full,
        graph,
        &plan.direct,
        &plan.threaded,
        &recurring,
        &responses,
        stats,
    ) {
        Ok(component) => component,
        Err(()) => return timeout(),
    };
    let Some((component, entry)) = component else {
        let mut depends_on = Vec::new();
        let states = graph.states.len() as u64;
        let skipped = assumption_check
            && !plan.groups.is_empty()
            && states > trace::DEPENDENCY_CHECK_STATE_LIMIT;
        if assumption_check && !skipped {
            for (group, metadata) in plan.groups.iter().enumerate() {
                if timed_out(graph) {
                    return timeout();
                }
                let reduced: Vec<_> = plan
                    .direct
                    .iter()
                    .filter(|condition| condition.group != group)
                    .cloned()
                    .collect();
                let threaded = plan
                    .threaded
                    .iter()
                    .filter(|family| family.group != group)
                    .cloned()
                    .collect::<Vec<_>>();
                match acceptance::accepting_component_with_conditions(
                    store, automaton, product, full, graph, &reduced, &threaded, &recurring,
                    &responses, stats,
                ) {
                    Ok(Some(_)) => depends_on.push(metadata.dependency.clone()),
                    Ok(None) => {}
                    Err(()) => return timeout(),
                }
            }
        }
        return LivenessResult {
            actual: Actual::Holds,
            trace: None,
            diagnosis: None,
            depends_on,
            dependency_note: skipped.then(|| trace::dependency_skipped_note(states)),
            error: None,
            reason: None,
        };
    };
    let members: HashSet<_> = component.iter().copied().collect();
    let mut recurring = recurring;
    recurring.extend(
        responses
            .iter()
            .filter(|response| acceptance::answered(product, &component, &members, response))
            .map(|response| response.answer.clone()),
    );
    let Some((start, prefix, cycle)) = lasso::lasso_edges_with_conditions(
        store,
        automaton,
        product,
        graph,
        &plan.direct,
        &plan.threaded,
        &component,
        &recurring,
        entry,
    ) else {
        return timeout();
    };
    let observer = view_trace::Observer::new(store, atoms, steps);
    let (spec, observer) = (&job.spec, Some(&observer));
    let counterexample = counterexample_trace(
        explorer, graph, product, spec, observer, start, &prefix, &cycle,
    );
    let decoded = trace::DecodedTrace {
        trace: counterexample.trace.clone(),
        states: counterexample.states,
    };
    let diagnosis = if let Some(view) = view_trace::view_step_diagnosis(&counterexample.trace) {
        Some(view)
    } else if trace::stuttering_is_allowed(explorer.checked, &job.spec, &counterexample.trace) {
        None
    } else {
        trace::stuttering_without_fairness(explorer.checked, &job.spec, &counterexample.trace)
            .or_else(|| {
                trace::diagnose_liveness(
                    explorer.model,
                    explorer.checked,
                    &job.scenario,
                    &job.spec,
                    &decoded,
                )
            })
    };
    LivenessResult {
        actual: Actual::Counterexample,
        diagnosis,
        trace: Some(counterexample.trace),
        depends_on: vec![],
        dependency_note: None,
        error: None,
        reason: None,
    }
}
