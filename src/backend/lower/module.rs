use super::*;
#[path = "filtered_pick.rs"]
mod filtered_pick;

pub(super) fn lower_with_mode(
    source: &source::Model,
    name: &str,
    checked: &Checked,
    apalache: Option<(&super::list_bounds::Bounds, usize)>,
    options: super::super::CompileOptions,
    supplied_symmetric_values: Option<&std::collections::BTreeMap<(String, String), String>>,
    inductive: bool,
) -> ast::Result<tla::Module> {
    let recursion_bounds = if let Some((list_bounds, heap_mb)) = apalache {
        super::recursion::apalache_bounds(source, list_bounds, heap_mb)?
    } else {
        std::collections::BTreeMap::new()
    };
    let apalache = apalache.is_some();
    let (uses_sequences, uses_folds) = super::module_features::features(source, apalache)?;
    let mut target_symbols = source
        .symbols
        .iter()
        .map(|s| tla::Symbol {
            source_name: s.source_name.clone(),
            generated_name: s.generated_name.clone(),
            origin: s.origin.clone(),
            ty: s.ty.clone(),
            signature: s.signature.clone(),
        })
        .collect::<Vec<_>>();
    let mut recursive_versions = std::collections::BTreeMap::new();
    for (function, bound) in &recursion_bounds {
        let source_symbol = source.symbol(*function);
        let mut versions = Vec::with_capacity(bound + 2);
        let suffixes = std::iter::once("exhausted".to_owned())
            .chain((0..*bound).map(|level| level.to_string()));
        for suffix in suffixes {
            let symbol = SymbolId(target_symbols.len());
            target_symbols.push(tla::Symbol {
                source_name: source_symbol.source_name.clone(),
                generated_name: format!("{}__unroll_{suffix}", source_symbol.generated_name),
                origin: source_symbol.origin.clone(),
                ty: source_symbol.ty.clone(),
                signature: source_symbol.signature.clone(),
            });
            versions.push(symbol);
        }
        versions.push(*function);
        recursive_versions.insert(*function, versions);
    }
    let mut fold_symbols = std::collections::HashMap::new();
    for (index, symbol) in source.symbols.iter().enumerate() {
        if let Some(builtin) = source::fold_public(&symbol.source_name) {
            fold_symbols.entry(builtin).or_insert(SymbolId(index));
        }
    }
    let fold_bodies = source
        .definitions
        .iter()
        .filter_map(|definition| {
            if let source::DefinitionKind::Function { body, .. } = definition.kind {
                Some((definition.symbol, body))
            } else {
                None
            }
        })
        .collect();
    let mut c = Lowering {
        fold_symbols,
        fold_bodies,
        key_proofs: super::fixed_keys::KeyProofs::new(source),
        source,
        module: tla::Module {
            name: name.into(),
            apalache,
            symbols: target_symbols,
            expressions: vec![],
            definitions: vec![],
            constants: source.parameters.clone(),
            variables: source.states.clone(),
            recursive: if apalache {
                std::collections::BTreeSet::new()
            } else {
                source
                    .function_contracts
                    .iter()
                    .filter_map(|(symbol, contract)| contract.recursive.then_some(*symbol))
                    .collect()
            },
            uses_sequences,
            uses_variants: apalache && source.records.values().any(|record| record.is_message()),
            uses_apalache: apalache && uses_folds,
            records: source
                .records
                .iter()
                .map(|(owner, record)| (*owner, record.fields.clone()))
                .collect(),
            record_constructors: source
                .records
                .iter()
                .map(|(owner, record)| (*owner, record.constructors.clone()))
                .collect(),
            source_expressions: vec![],
            runtime_checks: vec![],
            state_reads: vec![],
            text_moved: options.tla_passes.facts != super::super::EmitterFacts::Off,
            name_order: (!apalache && crate::plan::name_order::observable(source))
                .then(|| crate::plan::name_order::name_order(checked, source).items()),
            ledger: tla::Ledger::new(options.tla_passes.facts, options.strict_tla),
            rewrites: Lowering::new_log(),
        },
        origin: source.symbols[0].origin.clone(),
        expressions: vec![None; source.expressions.len()],
        actions: vec![None; source.actions.len()],
        runtime_guards: Default::default(),
        quantified_state_reads: Default::default(),
        guarded_updates: GuardedUpdates::new(source, checked, apalache && !inductive),
        texts: vec![],
        arguments: vec![],
        nodes: vec![],
        arms: vec![],
        cases: vec![],
        bodies: vec![],
        entries: vec![],
        types: vec![],
        empty_collections: vec![],
        value_order_operators: vec![],
        tuple_operators: Default::default(),
        variant_operators: Default::default(),
        tla_passes: options.tla_passes,
        inlined_copies: vec![],
        copied_values: vec![],
        nested: supplied_symmetric_values.is_some(),
        powers_of_two_constant: None,
        overlap_origin: None,
        apalache,
        apalache_inductive: apalache && inductive,
        strict_tla: options.strict_tla,
        fold_constant_eventually: options.fold_constant_eventually,
        simplify_temporal_negation: options.simplify_temporal_negation,
        keep_false_eventually: false,
        kept_false_eventually: Default::default(),
        assert_selector: None,
        assert_flags: vec![],
        mapped_selector: None,
        mapped_checks: vec![],
        stop_flag: None,
        symmetric_values: std::collections::BTreeMap::new(),
        recursive_versions,
        recursive_context: None,
        recursive_operator_context: None,
        frame: None,
        init_runtime_flags: vec![],
        step_actions: Default::default(),
        runtime: Default::default(),
        record_path: Vec::new(),
    };
    if !apalache {
        super::module_features::symmetric_constants(&mut c, checked, supplied_symmetric_values);
    }
    let mapped_asserts = super::mapped_asserts::checks(source, checked);
    if !source.assertions.is_empty() {
        let selector = c.special(crate::artifact::ASSERT_SELECTOR, Some(ValueType::Int));
        c.module.constants.push(selector);
        c.assert_selector = Some(selector);
        for (index, assertion) in source.assertions.iter().enumerate() {
            c.origin = assertion.origin.clone();
            let flag = c.special(&crate::artifact::assert_flag(index), Some(ValueType::Bool));
            c.module.variables.push(flag);
            c.assert_flags.push(flag);
        }
    }
    super::mapped_asserts::flags(&mut c, &mapped_asserts);
    if apalache
        && source.definitions.iter().any(|definition| {
            matches!(
                &definition.kind,
                source::DefinitionKind::Spec { action_constraints, .. }
                    if !action_constraints.is_empty()
            )
        })
    {
        let flag = c.special(crate::artifact::STOP_FLAG, Some(ValueType::Bool));
        c.module.variables.push(flag);
        c.stop_flag = Some(flag);
    }
    let frame = c.special(
        "vars",
        Some(ValueType::tuple(
            source
                .states
                .iter()
                .map(|state| source.symbol(*state).ty.clone().unwrap())
                .chain(c.assert_flags.iter().map(|_| ValueType::Bool))
                .collect(),
        )),
    );
    let variable_symbols = source
        .states
        .iter()
        .copied()
        .chain(c.assert_flags.iter().copied())
        .collect::<Vec<_>>();
    let vars = variable_symbols.into_iter().map(|s| c.name(s)).collect();
    let tuple = c.node(tla::Kind::Tuple(vars));
    c.define(frame, vec![], tuple, false, false);
    c.frame = Some(frame);
    c.step_actions = step_action_operators(&mut c, checked);
    for definition in &source.definitions {
        if source::fold_intrinsic(&source.symbol(definition.symbol).source_name).is_some()
            || source::library_intrinsic(&source.symbol(definition.symbol).source_name).is_some()
        {
            continue;
        }
        if !apalache
            && (source.update_arguments.contains_key(&definition.symbol)
                || source::fold_public(&source.symbol(definition.symbol).source_name)
                    == Some(source::Builtin::FoldFunctionOn))
        {
            continue;
        }
        c.origin = source.symbol(definition.symbol).origin.clone();
        if apalache
            && source
                .function_contracts
                .get(&definition.symbol)
                .is_some_and(|contract| contract.recursive)
            && let source::DefinitionKind::Function { parameters, body } = &definition.kind
        {
            let versions = c.recursive_versions[&definition.symbol].clone();
            for (level, version) in versions.iter().copied().enumerate() {
                c.expressions.fill(None);
                if level == 0 {
                    continue;
                }
                c.recursive_context = Some((definition.symbol, level));
                let mut value = c.expression(*body);
                if let Some(refinement) = source.result_refinements.get(&definition.symbol) {
                    let ty = source
                        .symbol(definition.symbol)
                        .signature
                        .as_ref()
                        .unwrap()
                        .result
                        .clone();
                    let origin = source.expression(*body).origin.clone();
                    let label = format!(
                        "{} return value",
                        source.symbol(definition.symbol).source_name
                    );
                    value = c.checked_value(&ty, refinement, value, &label, &origin);
                }
                c.define(
                    version,
                    parameters.clone(),
                    value,
                    level + 1 == versions.len(),
                    false,
                );
            }
            c.recursive_context = None;
            c.expressions.fill(None);
            continue;
        }
        let (parameters, value, assume) = match &definition.kind {
            source::DefinitionKind::Value(e) => {
                let temporal = !apalache
                    && checked.declarations.get(definition.symbol.0).is_some_and(|declaration| {
                        matches!(&declaration.kind, ast::DeclKind::Property(kind, _) if kind == "temporal")
                    });
                c.keep_false_eventually = temporal;
                let mut value = c.expression(*e);
                c.keep_false_eventually = false;
                if temporal {
                    value = c.keep_positive_false_eventually(value);
                }
                if !apalache
                    && checked.declarations.get(definition.symbol.0).is_some_and(|declaration| {
                        matches!(&declaration.kind, ast::DeclKind::Property(kind, _) if kind == "invariant")
                    })
                {
                    value = super::implied::reduce(&mut c, value);
                }
                if !apalache
                        && matches!(
                            source.expression(*e).effect.base,
                            source::Level::Constant | source::Level::State
                        )
                        && matches!(c.module.expressions[value.0].kind, tla::Kind::Name(_))
                        && checked.declarations.get(definition.symbol.0).is_some_and(|declaration| {
                            matches!(&declaration.kind, ast::DeclKind::Property(kind, _) if kind == "temporal")
                        })
                    {
                        let truth = c.truth();
                        value = c.node(tla::Kind::Binary(tla::Binary::Equal, value, truth));
                    }
                if checked_step(source, checked, definition.symbol, *e) {
                    value = c.checked_step_property(definition.symbol, value, frame);
                }
                if !apalache
                    && checked.declarations.get(definition.symbol.0).is_some_and(|declaration| {
                        matches!(&declaration.kind, ast::DeclKind::Property(kind, _) if kind == "temporal")
                    })
                {
                    c.record_state_reads(definition.symbol, value);
                }
                (vec![], value, false)
            }
            source::DefinitionKind::Assume(_) => (vec![], c.assumption(checked, definition), true),
            source::DefinitionKind::Reach(e) => {
                let value = c.expression(*e);
                c.define(definition.symbol, vec![], value, true, false);
                let negative = c.special(
                    &format!("not_{}", source.symbol(definition.symbol).generated_name),
                    Some(ValueType::Bool),
                );
                let reference = c.name(definition.symbol);
                let value = c.not(reference);
                c.define(negative, vec![], value, false, false);
                continue;
            }
            source::DefinitionKind::Function { parameters, body } => {
                let captured = c.capture_recursive_operator(definition.symbol);
                let raw_enabled = if crate::test_hook!(os "TLC_ENABLED").is_some() {
                    source
                        .symbol(definition.symbol)
                        .source_name
                        .strip_prefix("$enabled$")
                        .and_then(|target| {
                            source
                                .symbols
                                .iter()
                                .enumerate()
                                .find_map(|(index, symbol)| {
                                    (symbol.source_name == target
                                        && matches!(
                                            symbol.kind,
                                            source::SymbolKind::Action | source::SymbolKind::Branch
                                        ))
                                    .then_some(SymbolId(index))
                                })
                        })
                } else {
                    None
                };
                let function_set = c.boolean_function_set(definition.symbol, parameters, *body);
                let mut value = if let Some(value) = function_set {
                    value
                } else if let Some(target) = raw_enabled {
                    let target = c.name(target);
                    let action = if parameters.is_empty() {
                        target
                    } else {
                        let arguments = parameters
                            .iter()
                            .map(|parameter| c.name(*parameter))
                            .collect();
                        c.node(tla::Kind::Call(target, arguments))
                    };
                    c.node(tla::Kind::Enabled(action))
                } else {
                    c.expression(*body)
                };
                if let Some(refinement) = source.result_refinements.get(&definition.symbol) {
                    let ty = source
                        .symbol(definition.symbol)
                        .signature
                        .as_ref()
                        .unwrap()
                        .result
                        .clone();
                    let origin = source.expression(*body).origin.clone();
                    let label = format!(
                        "{} return value",
                        source.symbol(definition.symbol).source_name
                    );
                    value = c.checked_value(&ty, refinement, value, &label, &origin);
                }
                if let Some((helper, data_parameters)) = captured {
                    value = c.finish_recursive_operator(helper, &data_parameters, value);
                }
                (parameters.clone(), value, false)
            }
            source::DefinitionKind::Action { parameters, body } => {
                (parameters.clone(), c.action(*body), false)
            }
            source::DefinitionKind::Init(body) => (vec![], c.action(*body), false),
            source::DefinitionKind::Enum(variants) => {
                let values = variants
                    .iter()
                    .map(|variant| {
                        let text = c.text(variant.clone());
                        c.enum_value(definition.symbol, text)
                    })
                    .collect();
                (vec![], c.node(tla::Kind::Set(values)), false)
            }
            source::DefinitionKind::Spec { .. } => super::specification::lower_specification(
                &mut c, source, definition, apalache, frame,
            ),
        };
        c.define(definition.symbol, parameters, value, true, assume);
    }
    if apalache {
        c.add_apalache_runtime_flags(checked, frame);
        if let Some(reason) = crate::backend::text_stop::take() {
            return Err(checked.declarations[0].span.error(reason));
        }
    }
    for (index, flag) in c.assert_flags.clone().into_iter().enumerate() {
        let Some(assertion) = source.assertions.get(index) else {
            break;
        };
        c.origin = assertion.origin.clone();
        let flag = c.name(flag);
        let falsehood = c.node(tla::Kind::Literal(tla::Literal::Bool(false)));
        let value = c.equal(flag, falsehood);
        let invariant = c.special(
            &crate::artifact::assert_invariant(index),
            Some(ValueType::Bool),
        );
        c.define(invariant, vec![], value, false, false);
    }
    super::mapped_asserts::invariants(&mut c, &mapped_asserts);
    let mut declaration_indices = std::collections::BTreeMap::new();
    for (index, declaration) in checked.declarations.iter().enumerate() {
        declaration_indices
            .entry(declaration.name.as_str())
            .or_insert(index);
    }
    for d in &checked.declarations {
        if let ast::DeclKind::Scenario { values, .. } = &d.kind {
            for (parameter, value) in values {
                if plan::scenario_override(value)
                    || (apalache && plan::apalache_override(value))
                    || (c.module.name_order.is_some() && plan::holds_string(value))
                {
                    c.origin = value.span.clone();
                    let parameter_index = *declaration_indices
                        .get(parameter.as_str())
                        .expect("checked scenario parameter");
                    let ty = source.symbol(SymbolId(parameter_index)).ty.clone();
                    let symbol =
                        c.special(&plan::input_name(checked, &d.name, parameter), ty.clone());
                    let value = c.scenario_value(
                        value,
                        checked,
                        ty.as_ref().expect("checked scenario parameter type"),
                    )?;
                    c.define(symbol, vec![], value, false, false);
                }
            }
        }
    }
    let mut checks = vec![];
    let keep_domains = apalache || !c.proofs_on();
    for (state, domain) in source.fixed_domains.iter().filter(|_| keep_domains) {
        c.origin = source.symbol(*state).origin.clone();
        let variable = c.name(*state);
        let actual = c.domain(variable);
        let expected = c.expression(*domain);
        checks.push(c.equal(actual, expected));
    }
    for state in &source.states {
        let ty = source.symbol(*state).ty.as_ref().unwrap();
        let refinement = source.refinements.get(state).cloned().unwrap_or_default();
        if c.has_ranges(ty, &refinement, &mut std::collections::BTreeSet::new()) {
            if c.range_proofs_on() {
                c.module.text_moved = true;
                continue;
            }
            c.origin = source.symbol(*state).origin.clone();
            let value = c.name(*state);
            checks.push(c.range_predicate(ty, &refinement, value));
        }
    }
    c.range_assumptions();
    if inductive {
        checks.extend(c.string_closure_checks());
    }
    let value = c.node(tla::Kind::And(checks));
    let value = if apalache {
        c.guard_requires_error_type_checks(value)
    } else {
        value
    };
    let value = c.emitter_facts(value);
    let symbol = c.special("TaliaTypeOK", Some(ValueType::Bool));
    c.define(symbol, vec![], value, false, false);
    if inductive {
        c.define_inductive_types()?;
    }
    c.finish_module()?;
    Ok(c.module)
}
