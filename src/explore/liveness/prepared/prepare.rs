use super::*;

pub(in crate::explore) fn prepare_atoms<'a>(
    explorer: &Explorer<'a>,
    jobs: &[Job],
    scenario: &str,
    symmetric: bool,
    options: &Options,
    conditions: usize,
) -> Option<PreparedAtoms<'a>> {
    if symmetric || explorer.no_liveness_search {
        return None;
    }
    let mut literals = Vec::new();
    let mut columns = HashMap::default();
    let mut steps = Vec::new();
    let mut step_columns = HashMap::default();
    let mut prepared = false;
    for job in jobs
        .iter()
        .filter(|job| job.scenario == scenario && job.kind == "temporal")
    {
        let Some(property) = explorer.model.symbols.iter().position(|symbol| {
            symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
        }) else {
            continue;
        };
        let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
            continue;
        };
        let mut store = FormulaStore::new(explorer, &job.scenario);
        let Ok(root) = store.build(ExpressionRef::plain(*expression), true) else {
            continue;
        };
        prepared = true;
        if root > 1 {
            let _ = store.acceptance_disjuncts(root, None);
        }
        for formula in &store.formulas {
            match formula {
                Formula::Literal(expression, _) if !columns.contains_key(expression) => {
                    columns.insert(expression.clone(), literals.len());
                    literals.push(expression.clone());
                }
                Formula::Step(expression, inner, _) => {
                    let key = (expression.clone(), *inner);
                    if !step_columns.contains_key(&key) {
                        step_columns.insert(key.clone(), steps.len());
                        steps.push(key);
                    }
                }
                _ => {}
            }
        }
    }
    prepared |= jobs
        .iter()
        .any(|job| job.scenario == scenario && job.kind == "refinement_fairness");
    if !prepared {
        return None;
    }
    let literals_after_search = !options.fingerprint;
    if literals_after_search {
        literals.clear();
        columns.clear();
    }
    let made = edge_log::EdgeLog::new(options).and_then(|log| {
        let column = |name: &str, index: usize| {
            FixedColumn::<8>::create(log.folder().join(format!("{name}-{index:04}.col")))
        };
        let bits = (0..literals.len().div_ceil(64))
            .map(|index| column("atoms", index))
            .collect::<Result<Vec<_>, _>>()?;
        let step_bits = (0..steps.len().div_ceil(64))
            .map(|index| column("steps", index))
            .collect::<Result<Vec<_>, _>>()?;
        let edge_rows = column("edges", 0)?;
        let edge_flags = column("flags", 0)?;
        Ok((log, bits, step_bits, edge_rows, edge_flags))
    });
    let (log, bits, step_bits, edge_rows, edge_flags) = match made {
        Ok(made) => made,
        Err(error) => {
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            crate::observe::engine_event(
                "liveness_prepare",
                || serde_json::json!({ "error": error }),
            );
            #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
            let _ = error;
            return None;
        }
    };
    Some(PreparedAtoms {
        scenario: scenario.to_string(),
        faulty: vec![false; literals.len()],
        literals,
        columns,
        bits,
        states: 0,
        broken: false,
        step_faults: vec![None; steps.len()],
        steps,
        step_columns,
        step_bits,
        edges: 0,
        fault: None,
        edge_rows,
        edge_flags,
        wide: conditions > TAKEN_BITS,
        extras: None,
        ready: None,
        stack_budget: stack_budget(options),
        literals_after_search,
        cache: std::sync::Mutex::new(edge_log::BlockCache::new(edge_log::cache_budget(options))),
        read_fault: std::sync::Mutex::new(None),
        log,
    })
}
