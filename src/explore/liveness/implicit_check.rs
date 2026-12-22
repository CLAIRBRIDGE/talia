use super::product::ProductFailure;
use super::*;

pub(super) enum ImplicitOutcome<'a> {
    Done(LivenessResult),
    Product(Automaton, Product<'a>),
    Small(Automaton, Product<'a>, usize),
}

#[allow(clippy::too_many_arguments)]
pub(super) fn implicit_disjunct<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
    store: &mut FormulaStore<'_, 'a>,
    indices: &[Option<Value<'a>>],
    atoms: &mut AtomValues<'a>,
    steps: &mut StepValues<'a>,
    disjunct: &acceptance_conditions::Disjunct,
) -> ImplicitOutcome<'a> {
    let automaton_span = crate::observe::span("residual-automaton");
    let automaton = match residual_automaton(
        explorer,
        graph,
        store,
        None,
        indices,
        atoms,
        steps,
        disjunct.root,
        None,
    ) {
        Ok((automaton, _)) => automaton,
        Err(failure) => return ImplicitOutcome::Done(failure.verdict()),
    };
    drop(automaton_span);
    let (direct, groups) = match fairness(explorer, &job.scenario, &job.spec) {
        Ok(plan) => plan,
        Err(error) => return ImplicitOutcome::Done(failed(error.to_string())),
    };
    let store: &FormulaStore<'_, 'a> = store;
    let (atoms, steps): (&AtomValues<'a>, &StepValues<'a>) = (atoms, steps);
    let implicit_span = crate::observe::span("implicit-new");
    let implicit_new = Implicit::new(store, graph, &automaton, atoms, steps, disjunct);
    drop(implicit_span);
    let small = match implicit_new {
        None => None,
        Some(implicit) => {
            let search = |conditions: &[FairCondition<'a>]| {
                let _span = crate::observe::span("cycle-search");
                let decided =
                    cycle_search::search_implicit(store, &automaton, graph, conditions, &implicit);
                match (implicit.fault(), decided) {
                    (Some(fault), _) => Err(ProductFailure::ToolError(format!(
                        "liveness files: {fault}"
                    ))),
                    (None, Err(())) => Err(ProductFailure::Timeout),
                    (None, Ok(decided)) => Ok(decided),
                }
            };
            let (accepted, deferred) = match search(&direct) {
                Ok(decided) => decided,
                Err(failure) => return ImplicitOutcome::Done(failure.verdict()),
            };
            if accepted.is_empty() && deferred.is_empty() {
                let mut depends_on = Vec::new();
                let states = graph.states.len() as u64;
                let skipped = assumption_check
                    && !groups.is_empty()
                    && states > trace::DEPENDENCY_CHECK_STATE_LIMIT;
                if assumption_check && !skipped {
                    for (group, metadata) in groups.iter().enumerate() {
                        let reduced: Vec<_> = direct
                            .iter()
                            .filter(|condition| condition.group != group)
                            .cloned()
                            .collect();
                        match search(&reduced) {
                            Ok((accepted, deferred)) => {
                                if !accepted.is_empty() || !deferred.is_empty() {
                                    depends_on.push(metadata.dependency.clone());
                                }
                            }
                            Err(failure) => return ImplicitOutcome::Done(failure.verdict()),
                        }
                    }
                }
                return ImplicitOutcome::Done(LivenessResult {
                    actual: Actual::Holds,
                    trace: None,
                    diagnosis: None,
                    depends_on,
                    dependency_note: skipped.then(|| trace::dependency_skipped_note(states)),
                    error: None,
                    reason: None,
                });
            }
            if deferred.is_empty() {
                let _span = crate::observe::span("small-product");
                match small_product::small_product(&implicit, graph, &accepted) {
                    Ok((product, discovered)) => match implicit.fault() {
                        Some(fault) => {
                            return ImplicitOutcome::Done(failed(format!(
                                "liveness files: {fault}"
                            )));
                        }
                        None => Some((product, discovered)),
                    },
                    Err(()) => return ImplicitOutcome::Done(timeout()),
                }
            } else {
                None
            }
        }
    };
    if let Some((product, discovered)) = small {
        return ImplicitOutcome::Small(automaton, product, discovered);
    }
    let _span = crate::observe::span("built-product");
    match built_product(store, &automaton, graph, None, atoms, steps, None) {
        Ok(product) => ImplicitOutcome::Product(automaton, product),
        Err(failure) => ImplicitOutcome::Done(failure.verdict()),
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum CrossCheck {
    Compared,
    Skipped(&'static str),
}

pub(super) fn cross_check_verdicts(
    result: &LivenessResult,
    expected: &LivenessResult,
) -> CrossCheck {
    if expected.actual == Actual::Timeout {
        return CrossCheck::Skipped("the whole product was stopped before its verdict");
    }
    assert_eq!(
        (&result.actual, &result.trace, &result.diagnosis),
        (&expected.actual, &expected.trace, &expected.diagnosis),
        "the small product gives another lasso than the whole product"
    );
    CrossCheck::Compared
}

fn skipped_cross_check(job: &Job, reason: &'static str) {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event(
        "liveness_cross_check_skipped",
        || serde_json::json!({ "property": job.property, "reason": reason }),
    );
    let _ = (job, reason);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn small_counterexample<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    store: &FormulaStore<'_, 'a>,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    automaton: &Automaton,
    (mut product, discovered): (Product<'a>, usize),
    disjunct: &acceptance_conditions::Disjunct,
    stats: &mut acceptance::PrefixStats,
) -> LivenessResult {
    let verdict = |product: &mut Product<'a>, stats: &mut acceptance::PrefixStats| {
        let full = product.adjacency.clone();
        product_verdict(
            explorer,
            graph,
            job,
            false,
            store,
            (atoms, steps),
            automaton,
            product,
            &full,
            disjunct,
            stats,
        )
    };
    let result = verdict(&mut product, stats);
    let (vertices, edges) = (product.vertices.len(), product.edges.len());
    drop(product);
    if result.actual == Actual::Holds {
        return failed(
            "liveness: the product of an accepted component gives no lasso (a fault of Talia)"
                .into(),
        );
    }
    let mut compared = false;
    if prepared::cross_check() && result.actual == Actual::Counterexample {
        match built_product(store, automaton, graph, None, atoms, steps, None) {
            Ok(mut whole) => {
                let expected = verdict(&mut whole, &mut acceptance::PrefixStats::default());
                match cross_check_verdicts(&result, &expected) {
                    CrossCheck::Compared => compared = true,
                    CrossCheck::Skipped(reason) => skipped_cross_check(job, reason),
                }
            }
            Err(_) => skipped_cross_check(job, "the whole product was stopped while it was built"),
        }
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness_small_product", || {
        serde_json::json!({
            "property": job.property,
            "vertices": vertices,
            "edges": edges,
            "discovered": discovered,
            "actual": format!("{:?}", result.actual),
            "compared": compared,
        })
    });
    let _ = (vertices, edges, discovered, compared);
    result
}

#[cfg(test)]
mod cross_check_tests {
    use super::*;

    fn result(actual: Actual) -> LivenessResult {
        LivenessResult {
            actual,
            trace: None,
            diagnosis: None,
            depends_on: vec![],
            dependency_note: None,
            error: None,
            reason: None,
        }
    }

    #[test]
    fn a_cross_check_with_a_stopped_reference_does_not_assert() {
        let found = result(Actual::Counterexample);
        assert_eq!(
            cross_check_verdicts(&found, &result(Actual::Timeout)),
            CrossCheck::Skipped("the whole product was stopped before its verdict")
        );
    }

    #[test]
    fn a_cross_check_with_a_finished_reference_compares() {
        let found = result(Actual::Counterexample);
        assert_eq!(
            cross_check_verdicts(&found, &result(Actual::Counterexample)),
            CrossCheck::Compared
        );
    }

    #[test]
    #[should_panic(expected = "another lasso")]
    fn a_finished_reference_that_differs_is_a_fault() {
        cross_check_verdicts(&result(Actual::Counterexample), &result(Actual::Holds));
    }
}
