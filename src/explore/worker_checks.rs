use super::*;
use crate::explore::worker_panic::LockAny;

pub(super) fn analysis<'s>(search: &'s Search<'_, '_>) -> &'s dependencies::Analysis {
    search
        .analysis
        .get_or_init(|| dependencies::Analysis::new(search.explorer.model, search.properties))
}

pub(super) struct Checked {
    pub structural: bool,
    pub properties: Vec<String>,
}

pub(super) fn state<'a>(
    search: &Search<'_, 'a>,
    state: &State<'a>,
) -> Result<Checked, RuntimeError> {
    check(search, state, None, None)
}

pub(super) fn successor<'a>(
    search: &Search<'_, 'a>,
    before: &State<'a>,
    transition: &Transition<'a>,
) -> Result<Checked, RuntimeError> {
    crate::count!(property_checks_successor);
    if search.explorer.no_check_skip {
        return state(search, &transition.successor);
    }
    let plan = analysis(search);
    let Some(action) = plan
        .actions
        .get(transition.action.0)
        .and_then(Option::as_ref)
    else {
        return state(search, &transition.successor);
    };
    let writes = action.writes_with_changes(before, &transition.successor);
    let mut stack = [false; 16];
    let heap: Vec<bool>;
    let eligible: &[bool] = {
        let shared = search.shared.lock_any();
        let flag = |name: &String, kind: &String| {
            kind == "invariant" && !shared.graph.properties.contains_key(name)
        };
        if search.explorer.no_guard_lease || search.properties.len() > stack.len() {
            heap = search
                .properties
                .iter()
                .map(|(name, kind, _)| flag(name, kind))
                .collect();
            &heap
        } else {
            for (slot, (name, kind, _)) in stack.iter_mut().zip(search.properties.iter()) {
                *slot = flag(name, kind);
            }
            &stack[..search.properties.len()]
        }
    };
    check(
        search,
        &transition.successor,
        Some(before),
        Some((plan, &writes, eligible)),
    )
}

fn check<'a>(
    search: &Search<'_, 'a>,
    state: &State<'a>,
    before: Option<&State<'a>>,
    incremental: Option<(&dependencies::Analysis, &dependencies::Variables, &[bool])>,
) -> Result<Checked, RuntimeError> {
    crate::count!(property_checks);
    let mut environment = search.explorer.scenario_environment(search.scenario)?;
    let structural = search
        .explorer
        .structural_after(before, state, &mut environment)?;
    let mut properties = Vec::new();
    let mut counts = [0u64; 2];
    let mut cache = eval_cache::CacheLease::new();
    for (index, (name, kind, expression)) in search.properties.iter().enumerate() {
        if search.should_stop() {
            if super::stop_trace::on(search) {
                super::stop_trace::check_cut();
            }
            break;
        }
        let value = if let Some((plan, writes, eligible)) = incremental
            && eligible[index]
        {
            let mut value = true;
            for conjunct in &plan.conjuncts[index] {
                if conjunct.reads.state_only && !conjunct.reads.variables.intersects(writes) {
                    counts[0] += 1;
                    continue;
                }
                let memo = match &conjunct.memo_reads {
                    Some(reads) if !search.explorer.no_invariant_memo => {
                        let key = invariant_memo::key(conjunct.expression, reads, state);
                        let context = (search as *const _ as usize, search.started);
                        if search.explorer.invariant_memo_hit(context, &key) {
                            counts[0] += 1;
                            crate::count!(invariant_memo_hits);
                            continue;
                        }
                        Some(key)
                    }
                    _ => None,
                };
                counts[1] += 1;
                crate::count!(invariant_evals);
                if !search.explorer.eval_bool_cached(
                    conjunct.expression,
                    Some(state),
                    &mut environment,
                    &mut cache,
                )? {
                    value = false;
                    break;
                }
                if let Some(key) = memo {
                    search.explorer.invariant_memo_remember(key);
                }
            }
            value
        } else {
            counts[1] += 1;
            crate::count!(invariant_evals);
            match search.explorer.eval_bool_cached(
                *expression,
                Some(state),
                &mut environment,
                &mut cache,
            ) {
                Ok(value) => value,
                Err(error) if error.stop.is_none() && kind == "stopped_always" => {
                    properties.push(format!("{name}\0"));
                    continue;
                }
                Err(error) => return Err(error),
            }
        };
        if (kind == "reach" && value)
            || ((kind == "invariant" || kind == "stopped_always") && !value)
        {
            properties.push(name.clone());
        }
    }
    if search.explorer.diag_check_stats {
        for (total, count) in search.check_counts.iter().zip(counts) {
            total.fetch_add(count, Ordering::Relaxed);
        }
    }
    Ok(Checked {
        structural,
        properties,
    })
}

pub(super) fn step<'a>(
    search: &Search<'_, 'a>,
    (id, position, t): (usize, usize, usize),
    before: &State<'a>,
    encoded_before: &EncodedState,
    successor: &successor::Prepared<'a>,
    environment: &mut Environment<'a>,
) -> Result<(), RuntimeError> {
    let transition = &successor.transition;
    let at = (id, position, t);
    if let Some(assertion) = transition.assertion {
        let name = &search.explorer.model.assertions[assertion].name;
        record_step(search, at, name, transition);
    } else if !search.step_properties.is_empty() {
        let changed = if successor.key.is_none() {
            transition.successor != *before
        } else {
            successor.encoded.as_ref().expect("step successor bytes") != encoded_before
        };
        for (name, expression, every_step) in search.step_properties {
            if !changed && !every_step {
                continue;
            }
            if !search.explorer.eval_step_bool(
                *expression,
                before,
                &transition.successor,
                environment,
            )? {
                record_step(search, at, name, transition);
            }
        }
    }
    Ok(())
}

fn record_step<'a>(
    search: &Search<'_, 'a>,
    (id, position, t): (usize, usize, usize),
    name: &str,
    transition: &Transition<'a>,
) {
    let mut shared = search.shared.lock_any();
    let Shared { graph, labels, .. } = &mut *shared;
    if search.seen_disk.is_on() || search.renum.is_some() {
        let label = transitions::intern_label(transition, &mut graph.labels, labels);
        drop(shared);
        let kind = seen::records::Kind::Step {
            name: name.to_string(),
            successor: EncodedState::encode(&transition.successor),
            label,
        };
        let position = search.record_position(id, position);
        let record = seen::records::Record::new(position as u32, Some(t as u32), id, kind);
        search.defer_record(record);
        return;
    }
    if !graph.step_properties.contains_key(name) {
        let label = transitions::intern_label(transition, &mut graph.labels, labels);
        graph.step_properties.insert(
            name.to_string(),
            StepWitness {
                source: id,
                successor: transition.successor.clone(),
                label,
            },
        );
    }
    if let Some(job) = search
        .jobs
        .iter()
        .find(|job| job.scenario == search.scenario && job.property == name)
    {
        search.stop_job(graph, job);
    }
}
