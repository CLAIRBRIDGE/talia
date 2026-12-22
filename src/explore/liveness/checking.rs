use super::*;

pub(in crate::explore) enum StartDecision {
    Open,
    Tautology,
    InitialViolation(usize),
    AlwaysViolation(usize),
    AlwaysFault(String),
    Cut,
}

pub(in crate::explore) fn start_decision<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    scan_found_states: bool,
) -> StartDecision {
    let property = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
    });
    let Some(DefinitionKind::Value(expression)) = property.and_then(|at| explorer.definitions[at])
    else {
        return StartDecision::Open;
    };
    let mut store = FormulaStore::new(explorer, &job.scenario);
    let Ok(root) = store.build(ExpressionRef::plain(*expression), true) else {
        return StartDecision::Open;
    };
    if root == 1 {
        return StartDecision::Tautology;
    }
    let mut initial_only = vec![];
    let mut always = vec![];
    let mut pending = vec![(root, false)];
    while let Some((formula, under_always)) = pending.pop() {
        match &store.formulas[formula as usize] {
            Formula::Or(left, right) => {
                pending.extend([(*left, under_always), (*right, under_always)]);
            }
            Formula::Until(left, right) if store.formulas[*left as usize] == Formula::True => {
                pending.push((*right, true));
            }
            Formula::Literal(expression, negation_value) if under_always => {
                always.push((expression.clone(), *negation_value));
            }
            Formula::Literal(expression, negation_value) => {
                initial_only.push((expression.clone(), *negation_value));
            }
            _ => {}
        }
    }
    let fails = |state: usize, literals: &[(ExpressionRef<'a>, bool)]| {
        let values = graph_state(explorer, graph, state).map_err(|error| error.to_string())?;
        Ok::<bool, String>(literals.iter().any(|(expression, negation_value)| {
            matches!(
                store.eval(expression, Some(&values)),
                Ok(Value::Bool(value)) if value == *negation_value
            )
        }))
    };
    for state in 0..graph.initial_count {
        match (fails(state, &initial_only), fails(state, &always)) {
            (Err(error), _) | (_, Err(error)) => return StartDecision::AlwaysFault(error),
            (Ok(true), _) | (_, Ok(true)) => return StartDecision::InitialViolation(state),
            _ => {}
        }
    }
    if scan_found_states && !always.is_empty() {
        for state in graph.initial_count..graph.states.len() {
            if timed_out(graph) {
                return StartDecision::Cut;
            }
            match fails(state, &always) {
                Ok(true) => return StartDecision::AlwaysViolation(state),
                Ok(false) => {}
                Err(error) => return StartDecision::AlwaysFault(error),
            }
        }
    }
    StartDecision::Open
}

pub(in crate::explore) fn holds_at_2253(explorer: &Explorer<'_>, job: &Job) -> Option<bool> {
    let property = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
    });
    let DefinitionKind::Value(expression) = property.and_then(|at| explorer.definitions[at])?
    else {
        return None;
    };
    let mut store = FormulaStore::new(explorer, &job.scenario);
    let root = store.build(ExpressionRef::plain(*expression), true).ok()?;
    let mut pending = vec![root];
    while let Some(formula) = pending.pop() {
        match &store.formulas[formula as usize] {
            Formula::Or(left, right) => pending.extend([*left, *right]),
            Formula::Literal(..) => return Some(false),
            Formula::Until(left, right)
                if store.formulas[*left as usize] == Formula::True
                    && matches!(store.formulas[*right as usize], Formula::Literal(..)) =>
            {
                return Some(false);
            }
            _ => {}
        }
    }
    Some(true)
}

pub(in crate::explore) fn check<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
) -> LivenessResult {
    check_with_rule(explorer, graph, job, assumption_check, None)
}

pub(in crate::explore) fn check_with_rule<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
    rule: Option<&mut TlcViewRule>,
) -> LivenessResult {
    stack_meter::trim_before_job(&job.property);
    let result = check_job(explorer, graph, job, assumption_check, rule);
    stack_meter::after_job(&job.property);
    match system::fault(graph) {
        Some(fault) => failed(format!("liveness files: {fault}")),
        None => result,
    }
}

fn check_job<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
    mut rule: Option<&mut TlcViewRule>,
) -> LivenessResult {
    if timed_out(graph) {
        return timeout();
    }
    let property = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
    });
    let Some(property) = property else {
        return unsupported("temporal property is missing from the native IR");
    };
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
        return unsupported("temporal property is not a value expression");
    };
    let formula_span = crate::observe::span("formula");
    let mut store = FormulaStore::new(explorer, &job.scenario);
    let indexed = graph
        .symmetry
        .as_ref()
        .and_then(|group| indexed_property(&store, *expression, group).ok().flatten());
    let property_thread = indexed.as_ref().map(|(_, thread)| thread.clone());
    let expression = indexed
        .map(|(expression, _)| expression)
        .unwrap_or_else(|| ExpressionRef::plain(*expression));
    let root = match store.build(expression, true) {
        Ok(root) => root,
        Err(reason) => return unsupported(&reason),
    };
    if let Err(error) = store.check_inlined_requires(graph, property_thread.as_ref()) {
        return body_failed(graph, error);
    }
    if root == 1 {
        return LivenessResult {
            actual: Actual::Holds,
            trace: None,
            diagnosis: None,
            depends_on: vec![],
            dependency_note: None,
            error: None,
            reason: Some(trace::TAUTOLOGY_REASON.into()),
        };
    }
    let Some(disjuncts) = store.acceptance_disjuncts(root, graph.deadline) else {
        return timeout();
    };
    drop(formula_span);
    let indices = property_thread.as_ref().map_or_else(
        || vec![None],
        |thread| {
            symmetry_domains(graph.symmetry.as_ref().unwrap())
                .into_iter()
                .find(|domain| domain.contains(&thread.initial))
                .expect("indexed property domain is symmetric")
                .into_iter()
                .map(Some)
                .collect()
        },
    );
    let values = {
        let atoms_span = crate::observe::span("atoms");
        let atoms = AtomValues::evaluate(&store, graph, property_thread.as_ref());
        drop(atoms_span);
        atoms
    }
    .and_then(|atoms| {
        let _steps_span = crate::observe::span("steps");
        StepValues::evaluate(&store, graph, property_thread.as_ref(), &indices)
            .map(|steps| (atoms, steps))
    });
    let mut values = match values {
        Ok(values) => values,
        Err(_) if timed_out(graph) => return timeout(),
        Err(error) => return body_failed(graph, error),
    };
    let mut products = HashMap::default();
    let mut result = None;
    for disjunct in disjuncts {
        let disjunct = match rule {
            Some(_) => disjunct.without_responses(&mut store),
            None => disjunct,
        };
        let mut stats = acceptance::PrefixStats::default();
        let disjunct_span = crate::observe::span("disjunct");
        let mut branch = check_disjunct(
            explorer,
            graph,
            job,
            assumption_check,
            &mut store,
            property_thread.as_ref(),
            &indices,
            &mut values,
            &mut products,
            &disjunct,
            &mut stats,
            rule.as_deref_mut(),
        );
        drop(disjunct_span);
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let old_fallback = stats.canonical_failed && branch.actual == Actual::Holds;
        #[cfg(any(
            feature = "counters",
            all(feature = "native", not(target_arch = "wasm32"))
        ))]
        let mut fell_back = false;
        #[cfg(any(
            feature = "counters",
            all(feature = "native", not(target_arch = "wasm32"))
        ))]
        let mut fallback_tableau = 0;
        if stats.unanswered && branch.actual == Actual::Holds {
            let fallback = disjunct.without_responses(&mut store);
            branch = check_disjunct(
                explorer,
                graph,
                job,
                assumption_check,
                &mut store,
                property_thread.as_ref(),
                &indices,
                &mut values,
                &mut products,
                &fallback,
                &mut acceptance::PrefixStats::default(),
                rule.as_deref_mut(),
            );
            #[cfg(any(
                feature = "counters",
                all(feature = "native", not(target_arch = "wasm32"))
            ))]
            {
                fell_back = true;
            }
            #[cfg(any(
                feature = "counters",
                all(feature = "native", not(target_arch = "wasm32"))
            ))]
            {
                fallback_tableau = products
                    .get(&fallback.root)
                    .map_or(0, |(automaton, _, _)| automaton.states.len());
            }
        }
        crate::count!(leads_to_clauses, disjunct.responses.len());
        crate::count!(leads_to_components, stats.components);
        crate::count!(leads_to_canonical_failures, stats.canonical_failures);
        crate::count!(leads_to_clear_rejects, stats.clear_rejects);
        crate::count!(leads_to_joined_prefixes, stats.joined);
        crate::count!(leads_to_fallbacks, fell_back as u64);
        crate::count!(leads_to_fallback_tableau_states, fallback_tableau);
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if !disjunct.responses.is_empty() {
            crate::observe::engine_event("leads_to", || {
                serde_json::json!({
                    "property": job.property,
                    "clauses": disjunct.responses.len(),
                    "components": stats.components,
                    "canonical_failures": stats.canonical_failures,
                    "clear_rejects": stats.clear_rejects,
                    "joined": stats.joined,
                    "old_fallback": old_fallback as u8,
                    "fallback": fell_back as u8,
                    "fallback_tableau": fallback_tableau,
                })
            });
        }
        if branch.actual != Actual::Holds {
            return branch;
        }
        if let Some(previous) = &mut result {
            let previous: &mut LivenessResult = previous;
            for dependency in branch.depends_on {
                if !previous.depends_on.contains(&dependency) {
                    previous.depends_on.push(dependency);
                }
            }
            if branch.dependency_note.is_some() {
                previous.dependency_note = branch.dependency_note;
            }
        } else {
            result = Some(branch);
        }
    }
    result.expect("DNF contains at least one disjunct")
}

fn check_disjunct<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    assumption_check: bool,
    store: &mut FormulaStore<'_, 'a>,
    property_thread: Option<&PropertyThread<'a>>,
    indices: &[Option<Value<'a>>],
    (atoms, steps): &mut (AtomValues<'a>, StepValues<'a>),
    products: &mut HashMap<FormulaId, (Automaton, Product<'a>, Vec<Vec<u32>>)>,
    disjunct: &acceptance_conditions::Disjunct,
    stats: &mut acceptance::PrefixStats,
    rule: Option<&mut TlcViewRule>,
) -> LivenessResult {
    if !explorer.no_liveness_search
        && property_thread.is_none()
        && graph.symmetry.is_none()
        && rule.is_none()
        && !products.contains_key(&disjunct.root)
    {
        match implicit_disjunct(
            explorer,
            graph,
            job,
            assumption_check,
            store,
            indices,
            atoms,
            steps,
            disjunct,
        ) {
            ImplicitOutcome::Done(result) => return result,
            ImplicitOutcome::Product(automaton, product) => {
                let adjacency = product.adjacency.clone();
                products.insert(disjunct.root, (automaton, product, adjacency));
            }
            ImplicitOutcome::Small(automaton, product, discovered) => {
                return small_counterexample(
                    explorer,
                    graph,
                    job,
                    store,
                    atoms,
                    steps,
                    &automaton,
                    (product, discovered),
                    disjunct,
                    stats,
                );
            }
        }
    }
    if let Some((_, product, adjacency)) = products.get_mut(&disjunct.root) {
        product.adjacency.clone_from(adjacency);
    } else {
        let _span = crate::observe::span("residual-product");
        match residual_product(
            explorer,
            graph,
            store,
            property_thread,
            indices,
            atoms,
            steps,
            disjunct.root,
            rule,
        ) {
            Ok(built) => {
                products.insert(disjunct.root, built);
            }
            Err(failure) => return failure.verdict(),
        }
    }
    let (automaton, product, full) = products.get_mut(&disjunct.root).unwrap();
    let _span = crate::observe::span("product-verdict");
    product_verdict(
        explorer,
        graph,
        job,
        assumption_check,
        store,
        (atoms, steps),
        automaton,
        product,
        full,
        disjunct,
        stats,
    )
}
