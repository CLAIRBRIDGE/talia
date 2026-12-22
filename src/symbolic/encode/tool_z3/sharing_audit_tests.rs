use super::sharing_tests::{expression, prove, solver};
use super::tests::compile;
use super::*;

#[test]
fn audit11_dynamic_map_versions_have_linear_text() {
    let mut sizes = Vec::new();
    for count in [24, 48] {
        let (checked, mut compilation) = compile(
            "state n: Int\nstate m: Map(Int, Int)\ninit { n = 1\n m = {:} }\nstep { next {} }\nspec main {}\n",
        );
        let model = &mut compilation.source;
        let state = model.states[0];
        let read = expression(model, ExprKind::Name(state), ValueType::Int);
        let mut keys = Vec::new();
        let mut entries = Vec::new();
        for index in 0..count {
            let key = |model: &mut core::Model, offset: usize| {
                let offset = expression(
                    model,
                    ExprKind::Literal(Literal::Int(offset.to_string())),
                    ValueType::Int,
                );
                expression(
                    model,
                    ExprKind::Binary(Binary::Add, read, offset),
                    ValueType::Int,
                )
            };
            let value = expression(
                model,
                ExprKind::Literal(Literal::Int(index.to_string())),
                ValueType::Int,
            );
            keys.push((key(model, index), value));
            entries.push((key(model, index / 2), value));
        }
        let ty = ValueType::Map(ValueType::Int.into(), ValueType::Int.into());
        let literal = expression(model, ExprKind::MapLiteral(keys), ty.clone());
        let update = expression(
            model,
            ExprKind::MapUpdate {
                source: literal,
                entries: entries.clone(),
                fixed: false,
            },
            ty.clone(),
        );
        let fixed = expression(
            model,
            ExprKind::MapUpdate {
                source: literal,
                entries,
                fixed: true,
            },
            ty,
        );
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let mut environment = encoder.base_environment();
        let mut smt = solver();
        encoder.declare_prelude(&mut smt).unwrap();
        encoder.encode_base(&mut smt).unwrap();
        let start = encoder.pending_definitions.len();
        let terms = [literal, update, fixed]
            .map(|id| encoder.expr(id, 0, &mut environment, "true").unwrap());
        sizes.push(
            encoder.pending_definitions[start..]
                .iter()
                .map(String::len)
                .sum::<usize>(),
        );
        assert_eq!(encoder.errors.len(), 3 * count * (count - 1) / 2 + count);
        encoder.declare_pending(&mut smt).unwrap();
        for (term, last) in terms.iter().zip([count / 2 - 1, count - 1, count - 1]) {
            prove(
                &mut smt,
                &format!(
                    "(= ({} {}) {})",
                    map_size_selector(&ValueType::Int, &ValueType::Int),
                    term.text,
                    count
                ),
            );
            prove(
                &mut smt,
                &format!(
                    "(= (select ({} {}) (+ {} {})) {})",
                    map_values_selector(&ValueType::Int, &ValueType::Int),
                    term.text,
                    state_name(state, 0),
                    count / 2 - 1,
                    last
                ),
            );
        }
        for error in &encoder.errors {
            prove(&mut smt, &format!("(not {})", error.condition));
        }
    }
    assert!(sizes[1] < sizes[0] * 5 / 2, "map text sizes: {sizes:?}");
}

#[test]
fn audit19_helpers_capture_nested_state_depths() {
    let (checked, mut compilation) =
        compile("state n: Int\ninit { n = 0 }\nstep { next {} }\nspec main {}\n");
    let model = &mut compilation.source;
    let state = model.states[0];
    let current = expression(model, ExprKind::Name(state), ValueType::Int);
    let primed = expression(model, ExprKind::Prime(state), ValueType::Int);
    let later = expression(model, ExprKind::After(primed), ValueType::Int);
    let sum = expression(
        model,
        ExprKind::Binary(Binary::Add, current, primed),
        ValueType::Int,
    );
    let sum = expression(
        model,
        ExprKind::Binary(Binary::Add, sum, later),
        ValueType::Int,
    );
    let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
    let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    let depth = 1usize << 40;
    let term = encoder
        .expr(sum, depth, &mut encoder.base_environment(), "true")
        .unwrap();
    let mut smt = solver();
    encoder.declare_pending(&mut smt).unwrap();
    prove(
        &mut smt,
        &format!(
            "(let (({} 2) ({} 3) ({} 7)) (= {} 12))",
            state_name(state, depth),
            state_name(state, depth + 1),
            state_name(state, depth + 2),
            term.text,
        ),
    );
}

#[test]
fn audit19_lasso_witness_states_are_helper_parameters() {
    let (checked, compilation) = compile(include_str!(
        "../../../../tests/fixtures/liveness/constraint.tal"
    ));
    let model = &compilation.source;
    let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
    let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    let constraint = model
        .definitions
        .iter()
        .find_map(|definition| {
            if model.symbol(definition.symbol).source_name == "below_three"
                && let DefinitionKind::Value(expression) = definition.kind
            {
                return Some(expression);
            }
            None
        })
        .unwrap();
    let mut smt = solver();
    for (depth, value, live) in [(1usize << 40, "1", true), ((1usize << 40) + 3, "3", false)] {
        let term = encoder
            .expr(constraint, depth, &mut encoder.base_environment(), "true")
            .unwrap();
        encoder.declare_pending(&mut smt).unwrap();
        prove(
            &mut smt,
            &format!(
                "(let (({} {value})) (= {} {live}))",
                state_name(model.states[0], depth),
                term.text,
            ),
        );
    }

    let jobs = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind == "temporal")
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(jobs.len(), 2);
    let report = crate::symbolic::check(
        model,
        &checked,
        &jobs,
        8,
        std::time::Duration::from_secs(30),
        DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(report.jobs.len(), 2);
    for job in report.jobs {
        assert_eq!(
            job.actual,
            crate::trace::Actual::BoundedHolds,
            "{}: {:?}",
            job.property,
            job.error
        );
    }
}

#[test]
fn audit19_diagnostic_diamond_shares_helper_definitions() {
    let mut sizes = Vec::new();
    for depth in [24, 48] {
        let (checked, mut compilation) =
            compile("state n: Int\ninit { n = 0 }\nstep { next {} }\nspec main {}\n");
        let model = &mut compilation.source;
        let state = model.states[0];
        let mut node = expression(model, ExprKind::Name(state), ValueType::Int);
        for _ in 0..depth {
            node = expression(
                model,
                ExprKind::Binary(Binary::Add, node, node),
                ValueType::Int,
            );
        }
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let mut environment = encoder.base_environment();
        let term = encoder.expr(node, 0, &mut environment, "true").unwrap();
        assert_eq!(encoder.observations.len(), depth + 1);
        assert_eq!(encoder.pending_definitions.len(), depth);
        sizes.push(
            term.text.len()
                + encoder
                    .pending_definitions
                    .iter()
                    .map(String::len)
                    .sum::<usize>()
                + encoder
                    .observations
                    .iter()
                    .map(|o| o.condition.len() + o.term.len())
                    .sum::<usize>(),
        );
        let mut smt = solver();
        smt.declare_const(&state_name(state, 0), "Int").unwrap();
        encoder.declare_pending(&mut smt).unwrap();
        prove(
            &mut smt,
            &format!(
                "(= {} (* {} {}))",
                term.text,
                state_name(state, 0),
                1u64 << depth
            ),
        );
        smt.assert(&format!("(= {} 0)", state_name(state, 0)))
            .unwrap();
        for observation in &encoder.observations {
            prove(&mut smt, &format!("(not {})", observation.condition));
            prove(&mut smt, &format!("(= {} 0)", observation.term));
        }
    }
    assert!(
        sizes[1] < sizes[0] * 5 / 2,
        "diagnostic text sizes: {sizes:?}"
    );
}
